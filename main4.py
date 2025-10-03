import sys
import os
import json
import hashlib
import threading
from pathlib import Path
from PyQt5.QtWidgets import (QApplication, QMainWindow, QVBoxLayout, QHBoxLayout, 
                             QWidget, QPushButton, QSlider, QLabel, 
                             QTreeWidget, QTreeWidgetItem, QSplitter, QCheckBox, QStyle)
from PyQt5.QtCore import Qt, QTimer, QUrl, QThreadPool, QRunnable, QObject, pyqtSignal
from PyQt5.QtCore import QPointF
from PyQt5.QtMultimedia import QMediaPlayer, QMediaContent
from PyQt5.QtGui import QFont, QPixmap, QPalette, QColor, QDragEnterEvent, QDropEvent, QDrag
from PyQt5.QtCore import QMimeData
from PyQt5.QtMultimediaWidgets import QVideoWidget
import cv2
import subprocess
from concurrent.futures import ThreadPoolExecutor
import time
import win32api
from functools import partial
import vlc


class CustomSeekBar(QSlider):
    """Custom seek bar with A-B markers"""
    def __init__(self, orientation, parent=None):
        super().__init__(orientation)
        self.parent_player = parent
        self.setMouseTracking(True)
        
    def paintEvent(self, event):
        """Custom paint event to draw markers"""
        super().paintEvent(event)
        
        if not self.parent_player or not hasattr(self.parent_player, 'ab_markers'):
            return
            
        from PyQt5.QtGui import QPainter, QPen
        painter = QPainter(self)
        
        # Draw A-B markers
        slider_width = self.width()
        slider_height = self.height()
        
        if self.maximum() > 0:
            for position, marker_type, pair_id in self.parent_player.ab_markers:
                # Calculate x position on slider
                x_pos = int((position / self.maximum()) * slider_width)
                
                # Get color for this pair
                color_idx = pair_id % len(self.parent_player.marker_colors)
                color = self.parent_player.marker_colors[color_idx]
                
                # Draw marker
                pen = QPen(color, 3)
                painter.setPen(pen)
                
                # Draw triangle marker
                if marker_type == 'A':
                    # Draw downward triangle (▼)
                    points = [
                        QPointF(x_pos, 5),
                        QPointF(x_pos - 5, 15),
                        QPointF(x_pos + 5, 15)
                    ]
                else:  # marker_type == 'B'
                    # Draw downward triangle (▼)
                    points = [
                        QPointF(x_pos, 5),
                        QPointF(x_pos - 5, 15),
                        QPointF(x_pos + 5, 15)
                    ]
                
                from PyQt5.QtGui import QPolygonF
                triangle = QPolygonF(points)
                painter.setBrush(color)
                painter.drawPolygon(triangle)
                
                # Draw marker label
                painter.setPen(QPen(color, 1))
                painter.drawText(x_pos - 10, slider_height - 5, f"{marker_type}{pair_id}")
    
    def mousePressEvent(self, event):
        """Handle mouse press on markers"""
        if event.button() == Qt.LeftButton or event.button() == Qt.RightButton:
            if self.parent_player and hasattr(self.parent_player, 'ab_markers'):
                click_x = event.x()
                slider_width = self.width()
                
                # Check if click is on a marker
                if self.maximum() > 0:
                    for position, marker_type, pair_id in self.parent_player.ab_markers:
                        marker_x = int((position / self.maximum()) * slider_width)
                        
                        if abs(click_x - marker_x) <= 10:  # 10px tolerance
                            if event.button() == Qt.LeftButton:
                                # Left click: seek to marker
                                self.parent_player.seek_to_marker(position)
                                return
                            elif event.button() == Qt.RightButton:
                                # Right click: remove pair
                                self.parent_player.remove_ab_pair(pair_id)
                                return
        
        # Call original mouse press event
        super().mousePressEvent(event)

class VideoPlayer(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle("FFmpeg Video Player")
        self.setGeometry(100, 100, 2000, 1200)  # Window width 2000px, height 1200px (1.5x of 800)
        
        # Initialize variables
        self.current_file = None
        self.is_playing = False
        self.current_position = 0
        self.duration = 0
        self.playback_speed = 1.0
        self.speed_buttons = []  # Initialize speed buttons list
        self.volume = 100
        self.is_muted = False
        self.repeat_enabled = False
        self.wheel_step = 1  # seconds
        self.play_counts = {}
        self.file_hashes = {}
        self.file_info = {}  # Store detailed file information
        self.folder_states = {}  # Store folder completion states
        self.was_playing_before_seek = False
        self.loading_items = set()  # Track items currently being loaded
        self.loaded_paths = set()  # Track already loaded paths to prevent double loading
        self.thread_pool = QThreadPool()
        self.thread_pool.setMaxThreadCount(1)  # Reduced to 1 to prevent conflicts
        
        # A-B repeat functionality
        self.ab_markers = []  # List of (position, marker_type, pair_id) tuples
        self.current_ab_mode = False  # Track if we're setting A or B marker
        self.ab_repeat_enabled = False
        self.marker_pair_id = 0  # ID for marker pairs
        self.marker_colors = [
            QColor(255, 0, 0),    # Red
            QColor(0, 255, 0),    # Green
            QColor(0, 0, 255),    # Blue
            QColor(255, 255, 0),  # Yellow
            QColor(255, 0, 255),  # Magenta
            QColor(0, 255, 255),  # Cyan
            QColor(255, 128, 0),  # Orange
            QColor(128, 0, 255),  # Purple
        ]
        self.use_vlc = False  # Will be set in setup_media_player
        
        # Load existing play data
        self.load_play_data()
        
        # Setup UI
        self.setup_ui()
        self.setup_media_player()
        
        # Enable drag and drop
        self.setAcceptDrops(True)
        
    def setup_ui(self):
        central_widget = QWidget()
        self.setCentralWidget(central_widget)
        
        # Main layout
        main_layout = QHBoxLayout(central_widget)
        
        # Create splitter for folder tree and video area
        splitter = QSplitter(Qt.Horizontal)
        main_layout.addWidget(splitter)
        
        # Left panel - Folder tree
        self.setup_folder_tree()
        splitter.addWidget(self.folder_tree)
        
        # Right panel - Video player
        video_panel = QWidget()
        video_layout = QVBoxLayout(video_panel)
        
        # Video widget
        self.video_widget = QVideoWidget()
        self.video_widget.setMinimumHeight(300)
        self.video_widget.setAspectRatioMode(Qt.KeepAspectRatio)
        video_layout.addWidget(self.video_widget, 1)  # Give it stretch factor
        
        # Setup mouse events for video widget
        self.setup_video_widget_events()
        
        # Controls
        self.setup_controls(video_layout)
        
        splitter.addWidget(video_panel)
        splitter.setSizes([600, 1400])  # Tree panel 600px, video panel 1400px
        splitter.setStretchFactor(1, 1)  # Make video panel stretchable
        
    def setup_folder_tree(self):
        self.folder_tree = CustomTreeWidget(self)
        self.folder_tree.setHeaderLabels(["Name", "Folders", "Files", "Size"])  # Four columns
        self.folder_tree.itemClicked.connect(self.on_tree_item_clicked)
        self.folder_tree.itemExpanded.connect(self.on_tree_item_expanded)
        
        # Enable sorting with custom sort behavior
        self.folder_tree.setSortingEnabled(True)
        self.folder_tree.sortByColumn(0, Qt.AscendingOrder)  # Default sort by name
        
        # Enable drag and drop for external applications
        self.folder_tree.setDragEnabled(True)
        self.folder_tree.setAcceptDrops(True)
        self.folder_tree.setDropIndicatorShown(True)
        self.folder_tree.setDragDropMode(QTreeWidget.DragDrop)
        self.folder_tree.setSelectionMode(QTreeWidget.ExtendedSelection)  # Allow multi-selection
        
        # Set column widths
        self.folder_tree.setColumnWidth(0, 300)  # Name column
        self.folder_tree.setColumnWidth(1, 80)   # Folders column
        self.folder_tree.setColumnWidth(2, 80)   # Files column
        self.folder_tree.setColumnWidth(3, 120)  # Size column
        
        # Add all drives
        self.populate_drives()
        
        # Debug: Print loaded data on startup
        self.debug_loaded_data()
        
        # Auto-detect completed folders - use simple approach
        # Since Check Folders button works, just use that same process with delays
        QTimer.singleShot(5000, self.debug_check_all_folders)   # 5 seconds - same as Check Folders button
        
    def debug_loaded_data(self):
        """Debug function to verify loaded data"""
        print(f"Loaded play counts: {len(self.play_counts)} files")
        print(f"Loaded file hashes: {len(self.file_hashes)} files")
        print(f"Loaded folder states: {len(self.folder_states)} folders")
        
        # Show some examples
        played_files = [path for path, hash_val in self.file_hashes.items() 
                       if hash_val in self.play_counts and self.play_counts[hash_val] > 0]
        print(f"Files with play history: {len(played_files)}")
        if played_files:
            for i, file_path in enumerate(played_files[:5]):  # Show first 5
                hash_val = self.file_hashes[file_path]
                count = self.play_counts[hash_val]
                print(f"  {os.path.basename(file_path)}: {count} plays")
            if len(played_files) > 5:
                print(f"  ... and {len(played_files) - 5} more")
                
        # Debug folder states
        print(f"Loaded folder states: {len(self.folder_states)}")
        for folder_path, folder_data in self.folder_states.items():
            print(f"  FOLDER: {os.path.basename(folder_path)} -> {folder_data}")
                
    def refresh_all_folder_colors(self):
        """Simple method to refresh all folder colors based on their children's colors"""
        try:
            print("=== Starting folder color refresh ===")
            updated_folders = 0
            
            def check_folder_item(item):
                nonlocal updated_folders
                try:
                    item_path = item.data(0, Qt.UserRole)
                    if item_path and os.path.isdir(item_path):
                        # Check if all video file children are green
                        has_videos = False
                        all_green = True
                        video_count = 0
                        green_count = 0
                        
                        for i in range(item.childCount()):
                            child = item.child(i)
                            if not child or child.text(0) == "Loading...":
                                continue
                                
                            child_path = child.data(0, Qt.UserRole)
                            if child_path and os.path.isfile(child_path) and self.is_video_file(Path(child_path)):
                                has_videos = True
                                video_count += 1
                                color = child.foreground(0)
                                if color.color() == QColor(0, 150, 0):  # Green
                                    green_count += 1
                                else:
                                    all_green = False
                        
                        # Update folder color if needed
                        if has_videos and all_green and green_count > 0:
                            current_color = item.foreground(0).color()
                            if current_color != QColor(0, 100, 200):  # Not already blue
                                for col in range(4):
                                    item.setForeground(col, QColor(0, 100, 200))  # Blue
                                
                                # Update folder states
                                self.folder_states[item_path] = {
                                    "completed": True,
                                    "completion_time": time.strftime("%Y-%m-%d %H:%M:%S")
                                }
                                
                                updated_folders += 1
                                print(f"Updated folder to BLUE: {os.path.basename(item_path)} ({green_count}/{video_count} videos played)")
                    
                    # Recursively check children
                    for i in range(item.childCount()):
                        child = item.child(i)
                        if child:
                            check_folder_item(child)
                            
                except Exception as e:
                    print(f"Error checking folder item: {e}")
            
            # Check all top-level items
            for i in range(self.folder_tree.topLevelItemCount()):
                top_item = self.folder_tree.topLevelItem(i)
                if top_item:
                    check_folder_item(top_item)
            
            # Save updated states if any changes were made
            if updated_folders > 0:
                self.save_play_data()
                print(f"=== Updated {updated_folders} folders to blue ===")
            else:
                print("=== No folders needed updating ===")
            
        except Exception as e:
            print(f"Error refreshing folder colors: {e}")
            import traceback
            traceback.print_exc()
            
    def debug_check_all_folders(self):
        """Debug method to manually check all folders and their children colors"""
        print("=== DEBUG: Manual folder check started ===")
        
        def debug_check_item(item, depth=0):
            try:
                indent = "  " * depth
                item_path = item.data(0, Qt.UserRole)
                item_name = item.text(0)
                
                if item_path and os.path.isdir(item_path):
                    print(f"{indent}FOLDER: {item_name} -> {item_path}")
                    
                    # Check children
                    video_files = []
                    for i in range(item.childCount()):
                        child = item.child(i)
                        if not child or child.text(0) == "Loading...":
                            continue
                            
                        child_path = child.data(0, Qt.UserRole)
                        if child_path and os.path.isfile(child_path) and self.is_video_file(Path(child_path)):
                            color = child.foreground(0)
                            color_name = color.color().name()
                            video_files.append((child.text(0), color_name))
                    
                    if video_files:
                        print(f"{indent}  Video files in this folder:")
                        all_green = True
                        for filename, color_name in video_files:
                            print(f"{indent}    {filename}: {color_name}")
                            if color_name != "#009600":  # Green color
                                all_green = False
                        
                        folder_color = item.foreground(0).color().name()
                        print(f"{indent}  Folder color: {folder_color}")
                        print(f"{indent}  All videos green: {all_green}")
                        
                        if all_green and folder_color != "#006400":  # Should be blue
                            print(f"{indent}  *** SHOULD BE BLUE BUT ISN'T! ***")
                
                # Recursively check children
                for i in range(item.childCount()):
                    child = item.child(i)
                    if child and child.text(0) != "Loading...":
                        debug_check_item(child, depth + 1)
                        
            except Exception as e:
                print(f"Error in debug_check_item: {e}")
        
        # Check all top-level items
        for i in range(self.folder_tree.topLevelItemCount()):
            top_item = self.folder_tree.topLevelItem(i)
            if top_item:
                debug_check_item(top_item)
        
        print("=== DEBUG: Manual folder check completed ===")
        
        # Also try to force update colors
        print("=== DEBUG: Attempting force update ===")
        self.refresh_all_folder_colors()
        
        # Additionally, apply saved folder states
        print("=== DEBUG: Applying saved folder states ===")
        self.apply_saved_folder_states()
        
    def apply_saved_folder_states(self):
        """Apply saved folder states to tree items"""
        try:
            applied_count = 0
            for folder_path, folder_data in self.folder_states.items():
                if folder_data.get("completed", False):
                    # Find the tree item for this folder
                    folder_item = self.find_tree_item_by_path(folder_path)
                    if folder_item:
                        # Set to blue
                        for col in range(4):
                            folder_item.setForeground(col, QColor(0, 100, 200))
                        applied_count += 1
                        print(f"Applied saved blue state to: {os.path.basename(folder_path)}")
                    else:
                        print(f"Could not find tree item for saved folder: {folder_path}")
            
            print(f"Applied saved states to {applied_count} folders")
            
        except Exception as e:
            print(f"Error applying saved folder states: {e}")
            import traceback
            traceback.print_exc()
            
    def check_subfolder_on_expand(self, item):
        """Check and apply colors when a folder is expanded"""
        try:
            item_path = item.data(0, Qt.UserRole)
            if item_path and os.path.isdir(item_path):
                print(f"Folder expanded: {os.path.basename(item_path)}")
                
                # Apply saved states to child folders
                for i in range(item.childCount()):
                    child = item.child(i)
                    if not child or child.text(0) == "Loading...":
                        continue
                        
                    child_path = child.data(0, Qt.UserRole)
                    if child_path and os.path.isdir(child_path):
                        if child_path in self.folder_states and self.folder_states[child_path].get("completed", False):
                            for col in range(4):
                                child.setForeground(col, QColor(0, 100, 200))
                            print(f"Applied blue to expanded subfolder: {os.path.basename(child_path)}")
                
        except Exception as e:
            print(f"Error checking subfolder on expand: {e}")
            
    def test_json_functionality(self):
        """Test JSON save and load functionality"""
        print("=== TESTING JSON FUNCTIONALITY ===")
        
        # Test 1: Add a test folder state
        test_folder = "C:\\TEST_FOLDER"
        self.folder_states[test_folder] = {
            "completed": True,
            "completion_time": time.strftime("%Y-%m-%d %H:%M:%S"),
            "test": True
        }
        print(f"Added test folder state: {test_folder}")
        
        # Test 2: Save to JSON
        print("Saving to JSON...")
        self.save_play_data()
        
        # Test 3: Clear in-memory data
        original_folder_states = self.folder_states.copy()
        self.folder_states.clear()
        print("Cleared in-memory folder states")
        
        # Test 4: Load from JSON
        print("Loading from JSON...")
        self.load_play_data()
        
        # Test 5: Check if data was restored
        if test_folder in self.folder_states:
            print("SUCCESS: Test folder state was saved and loaded correctly!")
            print(f"Data: {self.folder_states[test_folder]}")
        else:
            print("FAILED: Test folder state was not saved/loaded")
            
        # Test 6: Check actual data
        print(f"Total folder states loaded: {len(self.folder_states)}")
        print("Folder states content:")
        for path, data in self.folder_states.items():
            print(f"  {path}: {data}")
            
        # Restore original data
        self.folder_states = original_folder_states
        print("=== JSON TEST COMPLETED ===")
        
        # Also check if JSON file exists and show its content
        try:
            with open("play_data.json", "r", encoding='utf-8') as f:
                json_content = json.load(f)
                folder_states_in_file = json_content.get("folder_states", {})
                print(f"JSON file contains {len(folder_states_in_file)} folder states:")
                for path, data in folder_states_in_file.items():
                    print(f"  FILE: {path} -> {data}")
        except Exception as e:
            print(f"Error reading JSON file: {e}")

    def simple_folder_color_test(self):
        """Simple test to manually set a folder to blue"""
        print("=== SIMPLE FOLDER COLOR TEST ===")
        
        # Let's specifically test the 馬 folder since we know it should be blue
        target_folder = "I:\\馬"
        print(f"Looking for folder: {target_folder}")
        
        folder_item = self.find_tree_item_by_path(target_folder)
        if folder_item:
            print(f"Found folder item: {folder_item.text(0)}")
            
            # Set to blue
            for col in range(4):
                folder_item.setForeground(col, QColor(0, 100, 200))
            print("Set folder to BLUE color")
            
            # Save to folder states (though it should already be there)
            self.folder_states[target_folder] = {
                "completed": True,
                "completion_time": time.strftime("%Y-%m-%d %H:%M:%S"),
                "manual_test": True
            }
            
            # Save to JSON
            self.save_play_data()
            print("Saved folder state to JSON")
            
            print("=== TEST COMPLETED - Folder should now be blue ===")
        else:
            print(f"Could not find folder {target_folder} in tree")
            print("Available folders:")
            
            # Show available folders
            def show_folders(item, depth=0):
                indent = "  " * depth
                item_path = item.data(0, Qt.UserRole)
                if item_path and os.path.isdir(item_path):
                    print(f"{indent}{item.text(0)} -> {item_path}")
                
                for i in range(item.childCount()):
                    child = item.child(i)
                    if child and child.text(0) != "Loading...":
                        show_folders(child, depth + 1)
            
            for i in range(self.folder_tree.topLevelItemCount()):
                top_item = self.folder_tree.topLevelItem(i)
                if top_item:
                    show_folders(top_item)
        
    def populate_drives(self):
        """Populate the tree with system drives"""
        drives = []
        if sys.platform.startswith('win'):
            try:
                drives = win32api.GetLogicalDriveStrings()
                drives = drives.split('\000')[:-1]
            except:
                drives = ['C:\\']  # Fallback
        else:
            drives = ['/']  # Unix-like systems
        
        for drive in drives:
            # Get drive label/name
            try:
                if sys.platform.startswith('win'):
                    drive_label = win32api.GetVolumeInformation(drive)[0]
                    if drive_label:
                        display_name = f"{drive} ({drive_label})"
                    else:
                        display_name = drive
                else:
                    display_name = drive
            except:
                display_name = drive
            
            drive_item = QTreeWidgetItem([display_name])
            drive_item.setData(0, Qt.UserRole, drive)
            drive_item.setIcon(0, self.style().standardIcon(QStyle.SP_DriveHDIcon))
            
            # Set drive color to black instead of blue to avoid confusion with completed folders
            drive_item.setForeground(0, QColor('black'))
            
            self.folder_tree.addTopLevelItem(drive_item)
            
            # Add a dummy child to make it expandable
            dummy = QTreeWidgetItem(["Loading..."])
            drive_item.addChild(dummy)
    
    def on_tree_item_expanded(self, item):
        """Load children when item is expanded"""
        path = item.data(0, Qt.UserRole)
        
        if not path:
            return
            
        # Always remove existing children to prevent duplicates during refresh
        # But preserve the expansion state flag
        was_already_expanded = path in self.loaded_paths
        
        # Remove dummy and existing children
        children_to_remove = []
        for i in range(item.childCount()):
            child = item.child(i)
            if child:
                children_to_remove.append(child)
        
        for child in children_to_remove:
            try:
                item.removeChild(child)
            except:
                pass
        
        # Verify path exists
        if not os.path.exists(path):
            return
        
        # Check if currently loading
        if path in self.loading_items:
            return
            
        # Mark as loaded and loading
        self.loaded_paths.add(path)
        self.loading_items.add(path)
        
        # Create and start background worker
        try:
            worker = TreeLoadWorker(path, item, self)
            worker.signals.finished.connect(lambda: self.loading_items.discard(path))
            worker.signals.finished.connect(lambda: self.check_subfolder_on_expand(item))
            worker.signals.error.connect(lambda err: print(f"Worker error: {err}"))
            self.thread_pool.start(worker)
        except Exception as e:
            print(f"Error starting worker: {e}")
            self.loading_items.discard(path)
    
    def populate_tree_item_sync(self, item, items_data):
        """Synchronously populate tree item with pre-processed data"""
        if not item or not items_data:
            return
            
        try:
            # Clear existing children except Loading... items
            existing_children = []
            for i in range(item.childCount()):
                child = item.child(i)
                if child and child.text(0) != "Loading...":
                    existing_children.append(child)
            
            # Add new items
            for child_data in items_data:
                try:
                    child_path, is_dir, file_hash, display_name, folder_count, file_count, size_str, raw_size = child_data
                    
                    child_item = CustomTreeWidgetItem(item)
                    child_item.setText(0, display_name)  # Name
                    child_item.setText(1, str(folder_count) if folder_count > 0 else "")  # Folders
                    child_item.setText(2, str(file_count) if file_count > 0 else "")    # Files
                    child_item.setText(3, size_str)      # Size
                    child_item.setData(0, Qt.UserRole, str(child_path))
                    
                    # Store raw values for sorting with type priority
                    type_priority = 0 if is_dir else 1
                    child_item.setData(0, Qt.UserRole + 1, type_priority)
                    child_item.setData(1, Qt.UserRole, -folder_count if is_dir else folder_count)
                    child_item.setData(2, Qt.UserRole, -file_count if is_dir else file_count)
                    child_item.setData(3, Qt.UserRole, -raw_size if is_dir else raw_size)
                    
                    if is_dir:
                        # Add dummy child for folders to show expand arrow
                        try:
                            dummy = QTreeWidgetItem(child_item)
                            dummy.setText(0, "Loading...")
                        except:
                            pass
                        
                        # Auto-check if folder should be completed based on existing play data
                        is_completed = self.auto_check_folder_completion(child_path)
                        
                        # Set color based on completion status
                        if is_completed:
                            # Blue for completed folders
                            for col in range(4):
                                try:
                                    child_item.setForeground(col, QColor(0, 100, 200))
                                except:
                                    pass
                        else:
                            # Brown for normal folders
                            for col in range(4):
                                try:
                                    child_item.setForeground(col, QColor(139, 69, 19))
                                except:
                                    pass
                    else:
                        # Color code based on play status
                        if not file_hash:
                            file_hash = self.file_hashes.get(str(child_path))
                        
                        if file_hash and file_hash in self.play_counts and self.play_counts[file_hash] > 0:
                            # Green for played files - all columns
                            for col in range(4):
                                try:
                                    child_item.setForeground(col, QColor(0, 150, 0))
                                except:
                                    pass
                        else:
                            # Purple for unplayed files - all columns
                            for col in range(4):
                                try:
                                    child_item.setForeground(col, QColor(128, 0, 128))
                                except:
                                    pass
                except Exception as e:
                    print(f"Error adding child item: {e}")
                    continue
        except Exception as e:
            print(f"Error in populate_tree_item_sync: {e}")
            
    def is_video_file(self, path):
        video_extensions = {'.mp4', '.avi', '.mov', '.mkv', '.wmv', '.flv', '.m4v', '.webm', 
                              '.mpg', '.mpeg', '.3gp', '.ts', '.mts', '.m2ts', '.asf', '.rm', 
                              '.rmvb', '.vob', '.ogv', '.dv', '.qt', '.amv', '.mp2', '.mpe',
                              '.mpv', '.m2v', '.3g2', '.mxf', '.roq', '.nsv', '.iso'}
        return path.suffix.lower() in video_extensions
        
    def on_tree_item_clicked(self, item, column):
        """Handle single click on tree items"""
        try:
            file_path = item.data(0, Qt.UserRole)
            if file_path and Path(file_path).exists():
                if Path(file_path).is_file() and self.is_video_file(Path(file_path)):
                    # Immediately update play count and color when clicked
                    self.update_clicked_item_color(item, file_path)
                    
                    # Load and play video file
                    self.load_video(file_path)
                    # Auto-play after loading
                    QTimer.singleShot(100, self.auto_play_loaded_video)
        except Exception as e:
            print(f"Error in on_tree_item_clicked: {e}")
            
    def refresh_folder_tree(self):
        """Simple refresh: save state, clear tree, restore state"""
        try:
            print("Starting simple tree refresh with full state preservation...")
            
            # Get all expanded paths (including deep nested ones)
            expanded_paths = self.get_all_expanded_paths_deep()
            print(f"Saving {len(expanded_paths)} expanded paths")
            
            # Clear everything and start fresh
            self.loaded_paths.clear()
            self.loading_items.clear()
            self.folder_tree.clear()
            
            # Rebuild from scratch
            self.populate_drives()
            
            # Restore all expansion states with multiple attempts
            if expanded_paths:
                QTimer.singleShot(1000, lambda: self.restore_all_expanded_paths(expanded_paths, 1))
            
            print("Simple tree refresh completed")
        except Exception as e:
            print(f"Error in simple refresh: {e}")
            
    def restore_all_expanded_paths(self, expanded_paths, attempt):
        """Restore expanded paths with multiple attempts"""
        if attempt > 5:  # Max 5 attempts
            print("Max restoration attempts reached")
            return
            
        print(f"Restoration attempt {attempt} for {len(expanded_paths)} paths")
        
        # Sort by depth (parent folders first)
        sorted_paths = sorted(expanded_paths, key=lambda x: x.count(os.path.sep))
        
        restored_count = 0
        remaining_paths = []
        
        for path in sorted_paths:
            item = self.find_tree_item_by_path(path)
            if item:
                if not item.isExpanded():
                    item.setExpanded(True)
                    restored_count += 1
                    print(f"Restored: {os.path.basename(path)}")
            else:
                remaining_paths.append(path)
                
        print(f"Attempt {attempt}: Restored {restored_count}, {len(remaining_paths)} remaining")
        
        # If there are still paths to restore, try again
        if remaining_paths and attempt < 5:
            QTimer.singleShot(2000, lambda: self.restore_all_expanded_paths(remaining_paths, attempt + 1))
        elif attempt == 5:
            # Final color application
            QTimer.singleShot(1000, self.debug_check_all_folders)
            

            
    def get_all_expanded_paths_deep(self):
        """Get all expanded paths recursively, including deeply nested ones"""
        expanded_paths = []
        
        def collect_expanded_recursive(item, depth=0):
            if depth > 20:  # Safety limit
                return
                
            if item.isExpanded():
                path = item.data(0, Qt.UserRole)
                if path:
                    expanded_paths.append(path)
                    print(f"{'  ' * depth}Expanded: {os.path.basename(path)} (depth {depth})")
            
            # Always check children, even if parent is not expanded (in case of partial expansion)
            for i in range(item.childCount()):
                child = item.child(i)
                if child and child.text(0) != "Loading...":
                    collect_expanded_recursive(child, depth + 1)
        
        # Check all top-level items
        for i in range(self.folder_tree.topLevelItemCount()):
            top_item = self.folder_tree.topLevelItem(i)
            if top_item:
                collect_expanded_recursive(top_item)
        
        return expanded_paths
    
    def restore_expanded_paths(self, expanded_paths):
        """Restore expanded state for the given paths"""
        if not expanded_paths:
            print("No expanded paths to restore")
            return
            
        print(f"Restoring {len(expanded_paths)} expanded paths")
        
        # Sort paths by depth (shorter paths first) to expand parents before children
        expanded_paths_sorted = sorted(expanded_paths, key=lambda x: x.count(os.path.sep))
        
        # First pass: expand all items and let them load
        for path in expanded_paths_sorted:
            item = self.find_tree_item_by_path(path)
            if item:
                if not item.isExpanded():
                    print(f"Expanding: {os.path.basename(path)}")
                    item.setExpanded(True)
                    # Trigger loading of children if needed
                    self.on_tree_item_expanded(item)
        
        # Second pass: wait and try again for items that may not have loaded yet
        QTimer.singleShot(2000, lambda: self.restore_expanded_paths_second_pass(expanded_paths_sorted))
        
    def restore_expanded_paths_second_pass(self, expanded_paths):
        """Second attempt to restore expansion state after items have had time to load"""
        restored_count = 0
        
        for path in expanded_paths:
            item = self.find_tree_item_by_path(path)
            if item:
                if not item.isExpanded():
                    item.setExpanded(True)
                    restored_count += 1
                    print(f"Restored (2nd pass): {os.path.basename(path)}")
                else:
                    print(f"Already expanded: {os.path.basename(path)}")
            else:
                print(f"Still could not find item: {path}")
        
        print(f"Second pass restored {restored_count} additional items")
        
        # Apply folder colors after all restoration attempts
        QTimer.singleShot(1000, self.debug_check_all_folders)
            
    def update_clicked_item_color(self, item, file_path):
        """Update the color of the clicked item immediately"""
        try:
            # First generate hash if not exists
            file_hash = self.file_hashes.get(file_path)
            if not file_hash:
                file_hash = self.get_file_hash(file_path)
                if file_hash:
                    self.file_hashes[file_path] = file_hash
            
            if file_hash:
                # Update play count immediately
                if file_hash not in self.play_counts:
                    self.play_counts[file_hash] = 0
                self.play_counts[file_hash] += 1
                
                # Update file info immediately
                try:
                    file_stat = os.stat(file_path)
                    self.file_info[file_hash] = {
                        "filename": os.path.basename(file_path),
                        "filepath": file_path,
                        "filesize": file_stat.st_size,
                        "modified_time": time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(file_stat.st_mtime)),
                        "first_played": self.file_info.get(file_hash, {}).get("first_played", time.strftime("%Y-%m-%d %H:%M:%S")),
                        "last_played": time.strftime("%Y-%m-%d %H:%M:%S"),
                        "play_count": self.play_counts[file_hash]
                    }
                except:
                    pass
                
                # Save to JSON file immediately
                self.save_play_data()
                
                # Set all columns to green immediately
                for col in range(4):
                    item.setForeground(col, QColor(0, 150, 0))  # Green for played files
                print(f"Immediately set {os.path.basename(file_path)} to green (played {self.play_counts[file_hash]} times)")
                
                # Update play count display immediately
                self.update_play_count_display()
                
                # Check and update parent folder status
                self.check_and_update_folder_completion(file_path)
                
        except Exception as e:
            print(f"Error updating clicked item color: {e}")
            
    def check_and_update_folder_completion(self, file_path):
        """Check if parent folder is now complete by examining tree item colors"""
        try:
            parent_dir = os.path.dirname(file_path)
            if not parent_dir or parent_dir == file_path:
                return
                
            print(f"DEBUG: Checking folder completion for: {parent_dir}")
            
            # Find the parent folder item in the tree
            parent_item = self.find_tree_item_by_path(parent_dir)
            if not parent_item:
                print(f"DEBUG: Parent folder item not found in tree: {parent_dir}")
                return
            
            print(f"DEBUG: Found parent item: {parent_item.text(0)}")
                
            # Check all video file children in the tree
            has_video_files = False
            all_videos_green = True
            video_count = 0
            green_count = 0
            
            for i in range(parent_item.childCount()):
                child = parent_item.child(i)
                if not child or child.text(0) == "Loading...":
                    continue
                    
                child_path = child.data(0, Qt.UserRole)
                if child_path and os.path.isfile(child_path) and self.is_video_file(Path(child_path)):
                    has_video_files = True
                    video_count += 1
                    
                    # Check if this child is green (played) by examining its color
                    color = child.foreground(0)
                    print(f"DEBUG: File {os.path.basename(child_path)} color: {color.color().name()}")
                    
                    if color.color() == QColor(0, 150, 0):  # Green
                        green_count += 1
                    else:
                        all_videos_green = False
            
            print(f"DEBUG: Found {video_count} video files, {green_count} are green")
            
            # Update folder color if all videos are green
            if has_video_files and all_videos_green:
                # Mark folder as completed and set to blue
                self.folder_states[parent_dir] = {
                    "completed": True,
                    "completion_time": time.strftime("%Y-%m-%d %H:%M:%S")
                }
                
                for col in range(4):
                    parent_item.setForeground(col, QColor(0, 100, 200))  # Blue
                    
                print(f"DEBUG: Successfully marked folder as BLUE: {os.path.basename(parent_dir)}")
                
                # Save to JSON immediately
                self.save_play_data()
                print(f"DEBUG: Saved folder state to JSON for: {os.path.basename(parent_dir)}")
            else:
                print(f"DEBUG: Folder NOT marked as complete - has_videos: {has_video_files}, all_green: {all_videos_green}")
            
        except Exception as e:
            print(f"DEBUG ERROR in checking folder completion: {e}")
            import traceback
            traceback.print_exc()
            
    def find_tree_item_by_path(self, target_path):
        """Find tree item by file path"""        
        def search_item(item):
            item_path = item.data(0, Qt.UserRole)
            if item_path == target_path:
                return item
                
            for i in range(item.childCount()):
                child = item.child(i)
                if child and child.text(0) != "Loading...":
                    result = search_item(child)
                    if result:
                        return result
            return None
        
        # Search all top-level items
        for i in range(self.folder_tree.topLevelItemCount()):
            top_item = self.folder_tree.topLevelItem(i)
            if top_item:
                result = search_item(top_item)
                if result:
                    return result
        
        return None
            
    def update_folder_color_in_tree(self, folder_path, completed):
        """Update folder color in the tree widget"""
        def find_and_update_folder(item):
            for i in range(item.childCount()):
                child = item.child(i)
                child_path = child.data(0, Qt.UserRole)
                
                if child_path == folder_path:
                    # Found the folder, update its color
                    color = QColor(0, 100, 200) if completed else QColor(139, 69, 19)  # Blue for completed, brown for normal
                    for col in range(4):
                        child.setForeground(col, color)
                    print(f"Updated folder {os.path.basename(folder_path)} color to {'blue (completed)' if completed else 'brown (normal)'}")
                    return True
                
                # Recursively search children
                if find_and_update_folder(child):
                    return True
            return False
        
        # Search all top-level items
        for i in range(self.folder_tree.topLevelItemCount()):
            top_item = self.folder_tree.topLevelItem(i)
            if find_and_update_folder(top_item):
                break
                
    def auto_play_loaded_video(self):
        """Auto-play the loaded video"""
        try:
            if self.current_file:
                if self.use_vlc:
                    if not self.vlc_player.is_playing():
                        if hasattr(self, 'playback_speed') and self.playback_speed != 1.0:
                            self.vlc_player.set_rate(float(self.playback_speed))
                        self.vlc_player.play()
                        self.play_button.setText("⏸")
                else:
                    if self.media_player.state() != QMediaPlayer.PlayingState:
                        if hasattr(self, 'playback_speed') and self.playback_speed != 1.0:
                            self.media_player.setPlaybackRate(float(self.playback_speed))
                        self.media_player.play()
                        self.play_button.setText("⏸")
        except Exception as e:
            print(f"Error in auto_play_loaded_video: {e}")
            
    def setup_controls(self, layout):
        # Seek bar
        seek_layout = QHBoxLayout()
        self.position_label = QLabel("00:00")
        self.seek_bar = CustomSeekBar(Qt.Horizontal, self)
        self.seek_bar.sliderPressed.connect(self.seek_start)
        self.seek_bar.sliderReleased.connect(self.seek_end)
        self.seek_bar.sliderMoved.connect(self.seek_to_position)
        self.seek_bar.mousePressEvent = self.seek_bar_mouse_press
        self.duration_label = QLabel("00:00")
        
        seek_layout.addWidget(self.position_label)
        seek_layout.addWidget(self.seek_bar)
        seek_layout.addWidget(self.duration_label)
        layout.addLayout(seek_layout)
        
        # Control buttons
        controls_layout = QHBoxLayout()
        
        # Play/Pause button - larger size
        self.play_button = QPushButton("▶")
        self.play_button.clicked.connect(self.toggle_play_pause)
        self.play_button.setMinimumSize(60, 40)
        self.play_button.setStyleSheet("font-size: 18px; font-weight: bold;")
        controls_layout.addWidget(self.play_button)
        
        # Speed buttons
        speeds = [1, 2, 5, 10, 20, 50, 100]
        self.speed_buttons = []
        for i, speed in enumerate(speeds):
            btn = QPushButton(f"{speed}x")
            # Store speed as button property and use direct method call
            btn.speed_value = speed
            btn.clicked.connect(lambda checked, button=btn: self.set_playback_speed(button.speed_value))
            btn.setMinimumSize(50, 35)
            btn.setStyleSheet("font-size: 14px; font-weight: bold;")
            self.speed_buttons.append(btn)
            controls_layout.addWidget(btn)
            
        # Volume controls - larger size
        self.mute_button = QPushButton("🔊")
        self.mute_button.clicked.connect(self.toggle_mute)
        self.mute_button.setMinimumSize(50, 35)
        self.mute_button.setStyleSheet("font-size: 16px;")
        self.volume_slider = QSlider(Qt.Horizontal)
        self.volume_slider.setRange(0, 200)  # Allow up to 200% volume
        self.volume_slider.setValue(100)
        self.volume_slider.valueChanged.connect(self.set_volume)
        self.volume_slider.setFixedWidth(120)  # Fixed width to prevent disappearing
        
        # Volume percentage label - larger size
        self.volume_label = QLabel("100%")
        self.volume_label.setFixedWidth(60)  # Wider for larger text
        self.volume_label.setStyleSheet("font-size: 14px; font-weight: bold;")
        
        controls_layout.addWidget(self.mute_button)
        controls_layout.addWidget(self.volume_slider)
        controls_layout.addWidget(self.volume_label)
        
        # Repeat checkbox - larger size
        self.repeat_checkbox = QCheckBox("Repeat")
        self.repeat_checkbox.toggled.connect(self.toggle_repeat)
        self.repeat_checkbox.setStyleSheet("font-size: 14px; font-weight: bold;")
        controls_layout.addWidget(self.repeat_checkbox)
        
        # A-B Repeat checkbox
        self.ab_repeat_checkbox = QCheckBox("A-B Repeat")
        self.ab_repeat_checkbox.toggled.connect(self.toggle_ab_repeat)
        self.ab_repeat_checkbox.setStyleSheet("font-size: 14px; font-weight: bold; color: red;")
        controls_layout.addWidget(self.ab_repeat_checkbox)
        
        # Play count display - larger and more prominent with Japanese text
        self.play_count_label = QLabel("再生回数: 0")
        self.play_count_label.setStyleSheet("color: blue; font-weight: bold; background-color: lightgray; padding: 8px; border-radius: 5px; font-size: 32px;")
        self.play_count_label.setMinimumSize(250, 60)
        controls_layout.addWidget(self.play_count_label)
        
        # Step size controls with Japanese text and larger size
        step_layout = QHBoxLayout()
        wheel_label = QLabel("ホイールステップ:")
        wheel_label.setStyleSheet("font-size: 28px; font-weight: bold;")
        step_layout.addWidget(wheel_label)
        self.step_label = QLabel(f"{self.wheel_step}秒")
        self.step_label.setStyleSheet("font-size: 28px; font-weight: bold; color: orange;")
        step_layout.addWidget(self.step_label)
        
        # Refresh tree button
        self.refresh_button = QPushButton("🔄 ツリー更新")
        self.refresh_button.clicked.connect(self.refresh_folder_tree)
        self.refresh_button.setMinimumSize(120, 35)
        self.refresh_button.setStyleSheet("font-size: 14px; font-weight: bold; background-color: lightblue;")
        step_layout.addWidget(self.refresh_button)
        
        controls_layout.addLayout(step_layout)
        layout.addLayout(controls_layout)
        
    def setup_media_player(self):
        # Use VLC backend for better speed control
        try:
            self.vlc_instance = vlc.Instance()
            self.vlc_player = self.vlc_instance.media_player_new()
            
            # Set VLC player to video widget
            if sys.platform.startswith('win'):
                self.vlc_player.set_hwnd(self.video_widget.winId())
            
            self.use_vlc = True
        except:
            # Fallback to QMediaPlayer
            self.media_player = QMediaPlayer(None, QMediaPlayer.VideoSurface)
            self.media_player.setVideoOutput(self.video_widget)
            self.media_player.positionChanged.connect(self.position_changed)
            self.media_player.durationChanged.connect(self.duration_changed)
            self.media_player.mediaStatusChanged.connect(self.media_status_changed)
            self.media_player.stateChanged.connect(self.player_state_changed)
            
            self.use_vlc = False
        
        # Timer for updating UI
        self.timer = QTimer()
        self.timer.timeout.connect(self.update_ui)
        self.timer.start(100)  # Update every 100ms
        
    def player_state_changed(self, state):
        """Handle media player state changes"""
        if state == QMediaPlayer.PlayingState:
            self.play_button.setText("⏸")
        elif state == QMediaPlayer.StoppedState and self.repeat_enabled:
            # Video ended and repeat is enabled - restart playback
            self.media_player.setPosition(0)
            self.media_player.play()
            print("Qt: Video ended, restarting due to repeat mode")
        else:
            self.play_button.setText("▶")
        
    def dragEnterEvent(self, event: QDragEnterEvent):
        if event.mimeData().hasUrls():
            event.accept()
        else:
            event.ignore()
            
    def dropEvent(self, event: QDropEvent):
        files = [u.toLocalFile() for u in event.mimeData().urls()]
        for file_path in files:
            if self.is_video_file(Path(file_path)):
                self.load_video(file_path)
                break
                
    def load_video(self, file_path):
        self.current_file = file_path
        
        if self.use_vlc:
            # Load with VLC
            media = self.vlc_instance.media_new(file_path)
            self.vlc_player.set_media(media)
        else:
            # Load with QMediaPlayer
            self.media_player.setMedia(QMediaContent(QUrl.fromLocalFile(file_path)))
        
        # Update file info and save data (async to avoid blocking UI)
        # Only update file info, don't increment play count again (already done in click handler)
        def update_file_info():
            try:
                file_hash = self.file_hashes.get(file_path)
                if not file_hash:
                    file_hash = self.get_file_hash(file_path)
                    if file_hash:
                        self.file_hashes[file_path] = file_hash
                
                if file_hash:
                    # Don't increment play count here - it's already done in click handler
                    current_count = self.play_counts.get(file_hash, 1)  # Use existing count
                    
                    # Store file information
                    file_stat = os.stat(file_path)
                    self.file_info[file_hash] = {
                        "filename": os.path.basename(file_path),
                        "filepath": file_path,
                        "filesize": file_stat.st_size,
                        "modified_time": time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(file_stat.st_mtime)),
                        "first_played": self.file_info.get(file_hash, {}).get("first_played", time.strftime("%Y-%m-%d %H:%M:%S")),
                        "last_played": time.strftime("%Y-%m-%d %H:%M:%S"),
                        "play_count": current_count
                    }
                    
                    self.save_play_data()
                    # Update UI on main thread
                    QTimer.singleShot(0, self.update_play_count_display)
            except Exception as e:
                print(f"Error updating file info: {e}")
        
        # Run in background
        threading.Thread(target=update_file_info, daemon=True).start()
        
        # Update UI
        self.update_play_count_display()
        
    def get_file_hash(self, file_path):
        """Generate SHA256 hash of file content (optimized)"""
        # Check if hash is already cached
        if file_path in self.file_hashes:
            return self.file_hashes[file_path]
            
        hash_sha256 = hashlib.sha256()
        try:
            file_size = os.path.getsize(file_path)
            # For large files, only hash first and last 64KB for speed
            if file_size > 1024 * 1024:  # 1MB
                with open(file_path, "rb") as f:
                    # Hash first 64KB
                    chunk = f.read(65536)
                    hash_sha256.update(chunk)
                    # Hash last 64KB
                    if file_size > 65536:
                        f.seek(-65536, 2)
                        chunk = f.read(65536)
                        hash_sha256.update(chunk)
            else:
                # Hash entire small file
                with open(file_path, "rb") as f:
                    for chunk in iter(lambda: f.read(4096), b""):
                        hash_sha256.update(chunk)
            
            file_hash = hash_sha256.hexdigest()
            self.file_hashes[file_path] = file_hash
            return file_hash
        except Exception as e:
            print(f"Error generating hash for {file_path}: {e}")
            return None
            
    def toggle_play_pause(self):
        if self.use_vlc:
            if self.vlc_player.is_playing():
                self.vlc_player.pause()
                self.play_button.setText("▶")
            else:
                self.vlc_player.play()
                self.play_button.setText("⏸")
        else:
            if self.media_player.state() == QMediaPlayer.PlayingState:
                self.media_player.pause()
                self.play_button.setText("▶")
            else:
                self.media_player.play()
                self.play_button.setText("⏸")
            
    def set_playback_speed(self, speed):
        self.playback_speed = float(speed)
        
        if self.use_vlc:
            # VLC has better speed control
            try:
                self.vlc_player.set_rate(self.playback_speed)
                print(f"VLC - Set speed to: {self.playback_speed}x")
            except Exception as e:
                print(f"VLC Error: {str(e)}")
        else:
            # QMediaPlayer (limited speed range)
            try:
                self.media_player.setPlaybackRate(self.playback_speed)
                current_rate = self.media_player.playbackRate()
                print(f"Qt - Requested: {self.playback_speed}x | Actual: {current_rate}x (Limited)")
            except Exception as e:
                print(f"Qt Error: {str(e)}")
        
        # Update button appearance to show active speed
        for btn in self.speed_buttons:
            if btn.speed_value == speed:
                btn.setStyleSheet("background-color: lightblue; font-weight: bold;")
            else:
                btn.setStyleSheet("")
        
    def toggle_mute(self):
        self.is_muted = not self.is_muted
        
        if self.use_vlc and hasattr(self, 'vlc_player'):
            try:
                self.vlc_player.audio_set_mute(self.is_muted)
            except:
                pass
        else:
            try:
                self.media_player.setMuted(self.is_muted)
            except:
                pass
                
        self.mute_button.setText("🔇" if self.is_muted else "🔊")
        
    def set_volume(self, value):
        self.volume = value
        
        # Update volume label
        self.volume_label.setText(f"{value}%")
        
        if self.use_vlc and hasattr(self, 'vlc_player'):
            try:
                # VLC volume range is 0-200, same as our slider
                self.vlc_player.audio_set_volume(value)
            except:
                pass
        else:
            try:
                # QMediaPlayer volume range is 0-100, so we need to cap it
                capped_volume = min(value, 100)
                self.media_player.setVolume(capped_volume)
            except:
                pass
        
    def toggle_repeat(self, checked):
        self.repeat_enabled = checked
        
    def seek_bar_mouse_press(self, event):
        """Handle mouse press on seek bar to jump to position"""
        if event.button() == Qt.LeftButton:
            try:
                # Calculate position based on click
                value = QSlider.minimum(self.seek_bar) + ((QSlider.maximum(self.seek_bar) - QSlider.minimum(self.seek_bar)) * event.x()) / self.seek_bar.width()
                self.seek_bar.setValue(int(value))
                self.seek_to_position(int(value))
            except:
                pass
        # Call original mouse press event
        QSlider.mousePressEvent(self.seek_bar, event)
    
    def seek_start(self):
        # Remember the current playing state
        if self.use_vlc and hasattr(self, 'vlc_player'):
            self.was_playing_before_seek = self.vlc_player.is_playing()
        else:
            self.was_playing_before_seek = (self.media_player.state() == QMediaPlayer.PlayingState)
        
    def seek_end(self):
        position = self.seek_bar.value()
        
        if self.use_vlc and hasattr(self, 'vlc_player'):
            try:
                # VLC uses position as percentage (0.0 to 1.0)
                if hasattr(self, 'duration') and self.duration > 0:
                    vlc_position = position / self.duration
                    self.vlc_player.set_position(vlc_position)
                # Always resume playing after seeking, even if video had ended
                if self.was_playing_before_seek or position < self.duration:
                    self.vlc_player.play()
                    self.play_button.setText("⏸")
            except:
                pass
        else:
            try:
                self.media_player.setPosition(position)
                # Always resume playing after seeking, even if video had ended
                if self.was_playing_before_seek or position < self.duration:
                    self.media_player.play()
                    self.play_button.setText("⏸")
            except:
                pass
            
    def seek_to_position(self, position):
        """Seek to specific position during slider movement"""
        if self.use_vlc and hasattr(self, 'vlc_player'):
            try:
                # VLC uses position as percentage (0.0 to 1.0)
                if hasattr(self, 'duration') and self.duration > 0:
                    vlc_position = position / self.duration
                    self.vlc_player.set_position(vlc_position)
            except:
                pass  # Ignore VLC seek errors
        else:
            try:
                self.media_player.setPosition(position)
            except:
                pass
            
    def position_changed(self, position):
        self.current_position = position
        if not self.seek_bar.isSliderDown():
            self.seek_bar.setValue(position)
        self.position_label.setText(self.format_time(position))
        
    def duration_changed(self, duration):
        self.duration = duration
        self.seek_bar.setRange(0, duration)
        self.duration_label.setText(self.format_time(duration))
        
    def media_status_changed(self, status):
        if status == QMediaPlayer.LoadedMedia:
            # Apply playback rate when media is loaded
            if hasattr(self, 'playback_speed'):
                self.media_player.setPlaybackRate(self.playback_speed)
                # Verify it was applied and update display
                actual_rate = self.media_player.playbackRate()
                self.speed_debug_label.setText(f"Media Loaded - Speed: {actual_rate}x")
        elif status == QMediaPlayer.EndOfMedia and self.repeat_enabled:
            # Reset to beginning and play again
            self.media_player.setPosition(0)
            self.media_player.play()
            self.play_button.setText("⏸")
            print("Repeating video playback")
            
    def format_time(self, ms):
        seconds = ms // 1000
        minutes = seconds // 60
        seconds = seconds % 60
        return f"{minutes:02d}:{seconds:02d}"
        
    def wheelEvent(self, event):
        """Handle wheel events for the main window - only in video area"""
        # Check if the wheel event is over the tree widget
        widget_under_mouse = self.childAt(event.pos())
        if widget_under_mouse and (widget_under_mouse == self.folder_tree or 
                                  self.folder_tree.isAncestorOf(widget_under_mouse)):
            # Let the tree widget handle the scroll
            return
            
        if self.current_file and hasattr(self, 'duration') and self.duration > 0:
            delta = event.angleDelta().y()
            if delta > 0:
                new_pos = max(0, self.current_position - (self.wheel_step * 1000))
            else:
                new_pos = min(self.duration, self.current_position + (self.wheel_step * 1000))
            if self.use_vlc and hasattr(self, 'vlc_player'):
                try:
                    vlc_position = new_pos / self.duration
                    self.vlc_player.set_position(vlc_position)
                    print(f"VLC wheel seek to: {vlc_position:.3f} (time: {new_pos}ms)")
                except:
                    pass
            else:
                try:
                    self.media_player.setPosition(new_pos)
                    print(f"Qt wheel seek to: {new_pos}ms")
                except:
                    pass
        event.accept()
    
    def setup_video_widget_events(self):
        """Setup mouse events directly on video widget"""
        def video_mouse_press_event(event):
            if event.button() == Qt.RightButton:
                self.wheel_step = min(60, self.wheel_step + 1)  # Max 60 seconds
                self.step_label.setText(f"{self.wheel_step}秒")
                print(f"Step increased to: {self.wheel_step}s")
            elif event.button() == Qt.LeftButton:
                self.wheel_step = max(1, self.wheel_step - 1)   # Min 1 second
                self.step_label.setText(f"{self.wheel_step}秒")
                print(f"Step decreased to: {self.wheel_step}s")
            event.accept()
        
        # Override the video widget's mouse press event
        self.video_widget.mousePressEvent = video_mouse_press_event
            
    def mousePressEvent(self, event):
        # This is now handled by video widget events
        # Keep this for clicks outside video area
        if event.button() == Qt.RightButton:
            self.wheel_step = min(60, self.wheel_step + 1)  # Max 60 seconds
        elif event.button() == Qt.LeftButton:
            self.wheel_step = max(1, self.wheel_step - 1)   # Min 1 second
        self.step_label.setText(f"{self.wheel_step}秒")
        super().mousePressEvent(event)
        
    def update_ui(self):
        if self.use_vlc and self.vlc_player:
            # Update position for VLC
            length = self.vlc_player.get_length()
            position = self.vlc_player.get_time()
            
            if length > 0:
                self.duration = length
                self.current_position = position
                
                if not self.seek_bar.isSliderDown():
                    self.seek_bar.setRange(0, length)
                    self.seek_bar.setValue(position)
                
                self.position_label.setText(self.format_time(position))
                self.duration_label.setText(self.format_time(length))
                
                # Check for end of media and repeat
                if position >= length - 100 and self.repeat_enabled:  # 100ms tolerance
                    self.vlc_player.set_position(0.0)
                    self.vlc_player.play()
                    print("VLC: Repeating video playback")
                
                # Check A-B repeat
                self.check_ab_repeat()
        
    def update_play_count_display(self):
        if self.current_file:
            file_hash = self.file_hashes.get(self.current_file)
            if file_hash:
                count = self.play_counts.get(file_hash, 0)
                self.play_count_label.setText(f"再生回数: {count}")
            else:
                self.play_count_label.setText("再生回数: 0")
        else:
            self.play_count_label.setText("再生回数: 0")
                
    def load_play_data(self):
        try:
            with open("play_data.json", "r", encoding='utf-8') as f:
                data = json.load(f)
                self.play_counts = data.get("play_counts", {})
                self.file_hashes = data.get("file_hashes", {})
                self.file_info = data.get("file_info", {})  # Store file metadata
                self.folder_states = data.get("folder_states", {})  # Store folder completion states
        except FileNotFoundError:
            self.play_counts = {}
            self.file_hashes = {}
            self.file_info = {}
            self.folder_states = {}
        except Exception as e:
            print(f"Error loading play data: {e}")
            self.play_counts = {}
            self.file_hashes = {}
            self.file_info = {}
            self.folder_states = {}
            
    def save_play_data(self):
        data = {
            "play_counts": self.play_counts,
            "file_hashes": self.file_hashes,
            "file_info": self.file_info,
            "folder_states": self.folder_states,  # Save folder completion states
            "last_updated": time.strftime("%Y-%m-%d %H:%M:%S")
        }
        try:
            with open("play_data.json", "w", encoding='utf-8') as f:
                json.dump(data, f, indent=2, ensure_ascii=False)
        except Exception as e:
            print(f"Error saving play data: {e}")

class WorkerSignals(QObject):
    """Signals for background worker"""
    finished = pyqtSignal()
    result = pyqtSignal(object, object)  # item, items_data
    error = pyqtSignal(str)

class CustomTreeWidget(QTreeWidget):
    """Custom tree widget with drag and drop support"""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.parent_player = parent
        self.setAcceptDrops(True)
        self.setDragEnabled(True)
        self.setDragDropMode(QTreeWidget.DragDrop)
        
    def mousePressEvent(self, event):
        """Handle mouse press to initiate drag"""
        if event.button() == Qt.LeftButton:
            self.drag_start_position = event.pos()
        super().mousePressEvent(event)
        
    def mouseMoveEvent(self, event):
        """Handle mouse move to start drag operation"""
        if not (event.buttons() & Qt.LeftButton):
            return
            
        if not hasattr(self, 'drag_start_position'):
            return
            
        if ((event.pos() - self.drag_start_position).manhattanLength() < 
            QApplication.startDragDistance()):
            return
            
        # Check if we have selected items
        items = self.selectedItems()
        if not items:
            return
            
        # Start drag operation
        self.performDrag()
        
    def performDrag(self):
        """Perform the actual drag operation"""
        try:
            items = self.selectedItems()
            if not items:
                return
                
            # Create mime data with file URLs
            mime_data = QMimeData()
            urls = []
            
            for item in items:
                file_path = item.data(0, Qt.UserRole)
                if file_path and os.path.exists(file_path):
                    urls.append(QUrl.fromLocalFile(file_path))
            
            if urls:
                mime_data.setUrls(urls)
                
                # Create drag object
                drag = QDrag(self)
                drag.setMimeData(mime_data)
                
                # Execute drag with both copy and move actions
                result = drag.exec_(Qt.CopyAction | Qt.MoveAction, Qt.CopyAction)
                
        except Exception as e:
            print(f"Error in performDrag: {e}")
    
    def dragEnterEvent(self, event):
        if event.mimeData().hasUrls():
            event.acceptProposedAction()
        else:
            super().dragEnterEvent(event)
            
    def dragMoveEvent(self, event):
        if event.mimeData().hasUrls():
            event.acceptProposedAction()
        else:
            super().dragMoveEvent(event)
            
    def dropEvent(self, event):
        if event.mimeData().hasUrls():
            # Get drop target
            item = self.itemAt(event.pos())
            if item:
                target_path = item.data(0, Qt.UserRole)
                if target_path and os.path.isdir(target_path):
                    # Get source files
                    source_files = [url.toLocalFile() for url in event.mimeData().urls()]
                    
                    # Check modifiers
                    modifiers = event.keyboardModifiers()
                    if modifiers & Qt.ShiftModifier:
                        # Move files
                        self.move_files(source_files, target_path)
                    elif modifiers & Qt.ControlModifier:
                        # Copy files
                        self.copy_files(source_files, target_path)
                    else:
                        # Default: copy
                        self.copy_files(source_files, target_path)
                        
                    event.acceptProposedAction()
                    return
        
        super().dropEvent(event)
        
    def move_files(self, source_files, target_dir):
        """Move files to target directory"""
        import shutil
        for source_file in source_files:
            if os.path.exists(source_file):
                try:
                    filename = os.path.basename(source_file)
                    target_file = os.path.join(target_dir, filename)
                    shutil.move(source_file, target_file)
                    print(f"Moved: {source_file} -> {target_file}")
                except Exception as e:
                    print(f"Error moving {source_file}: {e}")
                    
    def copy_files(self, source_files, target_dir):
        """Copy files to target directory"""
        import shutil
        for source_file in source_files:
            if os.path.exists(source_file):
                try:
                    filename = os.path.basename(source_file)
                    target_file = os.path.join(target_dir, filename)
                    if os.path.isfile(source_file):
                        shutil.copy2(source_file, target_file)
                    elif os.path.isdir(source_file):
                        shutil.copytree(source_file, target_file)
                    print(f"Copied: {source_file} -> {target_file}")
                except Exception as e:
                    print(f"Error copying {source_file}: {e}")

class CustomTreeWidgetItem(QTreeWidgetItem):
    """Custom tree widget item with folder-first sorting"""
    def __lt__(self, other):
        column = self.treeWidget().sortColumn()
        
        # Get type priority (0 for folders, 1 for files)
        self_type = self.data(0, Qt.UserRole + 1) or 0
        other_type = other.data(0, Qt.UserRole + 1) or 0
        
        # If different types, folders come first
        if self_type != other_type:
            return self_type < other_type
        
        # Same type, sort by the selected column
        if column == 0:  # Name column
            return self.text(0).lower() < other.text(0).lower()
        elif column in [1, 2, 3]:  # Numeric columns
            self_val = self.data(column, Qt.UserRole) or 0
            other_val = other.data(column, Qt.UserRole) or 0
            # For folders, we stored negative values, so compare directly
            return abs(self_val) < abs(other_val)
        
        return super().__lt__(other)

class TreeLoadWorker(QRunnable):
    """Background worker for loading tree items"""
    def __init__(self, path, item, parent_widget):
        super().__init__()
        self.path = path
        self.item = item
        self.parent_widget = parent_widget
        self.signals = WorkerSignals()
        self.signals.result.connect(self.parent_widget.populate_tree_item_sync)
        
    def run(self):
        """Load directory contents in background"""
        try:
            path_obj = Path(self.path)
            if not path_obj.exists() or not path_obj.is_dir():
                self.signals.finished.emit()
                return
                
            items_data = []
            
            try:
                dir_items = []
                file_items = []
                
                # Use os.scandir for better performance
                with os.scandir(self.path) as entries:
                    count = 0
                    for entry in entries:
                        count += 1
                        if count > 500:  # Limit to prevent crashes
                            break
                            
                        try:
                            if entry.is_dir(follow_symlinks=False):
                                # Recursively check if directory contains video files (up to depth limit)
                                has_videos, folder_count, file_count, total_size = self.check_directory_for_videos(entry.path, max_depth=5)
                                
                                # Only add directories with video files
                                if has_videos:
                                    # Format size
                                    if total_size > 0:
                                        if total_size >= 1024**3:  # GB
                                            size_str = f"{total_size / (1024**3):.1f}GB"
                                        elif total_size >= 1024**2:  # MB
                                            size_str = f"{total_size / (1024**2):.1f}MB"
                                        else:  # KB
                                            size_str = f"{total_size / 1024:.1f}KB"
                                    else:
                                        size_str = ""
                                    
                                    dir_items.append((
                                        entry.path, True, None, entry.name,
                                        folder_count, file_count, size_str, total_size
                                    ))
                                
                            elif entry.is_file(follow_symlinks=False):
                                if self.parent_widget.is_video_file(Path(entry.name)):
                                    # Get file hash from cache or generate it
                                    file_hash = self.parent_widget.file_hashes.get(entry.path)
                                    
                                    # If hash doesn't exist, generate it for proper color coding
                                    if not file_hash:
                                        try:
                                            file_hash = self.parent_widget.get_file_hash(entry.path)
                                            if file_hash:
                                                self.parent_widget.file_hashes[entry.path] = file_hash
                                        except:
                                            pass
                                    
                                    # Get file size
                                    try:
                                        file_size = entry.stat().st_size
                                        if file_size >= 1024**3:  # GB
                                            size_str = f"{file_size / (1024**3):.1f}GB"
                                        elif file_size >= 1024**2:  # MB
                                            size_str = f"{file_size / (1024**2):.1f}MB"
                                        else:  # KB
                                            size_str = f"{file_size / 1024:.1f}KB"
                                    except:
                                        size_str = "Unknown"
                                        file_size = 0
                                    
                                    file_items.append((
                                        entry.path, False, file_hash, entry.name,
                                        0, 1, size_str, file_size
                                    ))
                        except (PermissionError, OSError):
                            continue
                
                # Sort items
                dir_items.sort(key=lambda x: x[3].lower())
                file_items.sort(key=lambda x: x[3].lower())
                items_data = dir_items + file_items
                
            except (PermissionError, OSError) as e:
                print(f"Permission error accessing {self.path}: {e}")
                
            self.signals.result.emit(self.item, items_data)
            
        except Exception as e:
            print(f"Error in TreeLoadWorker: {e}")
            self.signals.error.emit(str(e))
        finally:
            self.signals.finished.emit()
    
    def check_and_update_parent_folder_color(self, parent_item):
        """Check if all video files in a folder are played and update folder color"""
        try:
            folder_path = parent_item.data(0, Qt.UserRole)
            if not folder_path or not os.path.isdir(folder_path):
                return
            
            has_video_files = False
            all_videos_played = True
            video_count = 0
            green_count = 0
            
            print(f"DEBUG TreeWorker: Checking folder: {os.path.basename(folder_path)}")
            
            # Check all child items in the tree
            for i in range(parent_item.childCount()):
                child = parent_item.child(i)
                if not child or child.text(0) == "Loading...":
                    continue
                    
                child_path = child.data(0, Qt.UserRole)
                if child_path and os.path.isfile(child_path) and self.parent_widget.is_video_file(Path(child_path)):
                    has_video_files = True
                    video_count += 1
                    
                    # Check if this child is green (played) by examining its color
                    color = child.foreground(0)
                    color_name = color.color().name()
                    print(f"DEBUG TreeWorker: File {os.path.basename(child_path)} color: {color_name}")
                    
                    if color.color() == QColor(0, 150, 0):  # Green
                        green_count += 1
                    else:
                        all_videos_played = False
            
            print(f"DEBUG TreeWorker: {video_count} videos, {green_count} green")
            
            # Update folder color based on children
            if has_video_files and all_videos_played and green_count > 0:
                # Mark folder as completed and set to blue
                self.parent_widget.folder_states[folder_path] = {
                    "completed": True,
                    "completion_time": time.strftime("%Y-%m-%d %H:%M:%S")
                }
                
                for col in range(4):
                    parent_item.setForeground(col, QColor(0, 100, 200))  # Blue
                    
                print(f"DEBUG TreeWorker: Folder marked BLUE: {os.path.basename(folder_path)}")
                
                # Save to JSON on main thread to avoid threading issues
                QTimer.singleShot(0, self.parent_widget.save_play_data)
            else:
                print(f"DEBUG TreeWorker: Folder not marked - has_videos:{has_video_files}, all_played:{all_videos_played}, green_count:{green_count}")
            
        except Exception as e:
            print(f"Error checking parent folder color: {e}")
            import traceback
            traceback.print_exc()
            
    def apply_saved_states_to_new_items(self, parent_item):
        """Apply saved folder states to newly created folder items"""
        try:
            for i in range(parent_item.childCount()):
                child = parent_item.child(i)
                if not child or child.text(0) == "Loading...":
                    continue
                    
                child_path = child.data(0, Qt.UserRole)
                if child_path and os.path.isdir(child_path):
                    # Check if this folder has a saved completed state
                    if child_path in self.parent_widget.folder_states:
                        folder_data = self.parent_widget.folder_states[child_path]
                        if folder_data.get("completed", False):
                            # Set to blue
                            for col in range(4):
                                child.setForeground(col, QColor(0, 100, 200))
                            print(f"Applied saved state: {os.path.basename(child_path)} -> BLUE")
                            
        except Exception as e:
            print(f"Error applying saved states to new items: {e}")
    
    def check_directory_for_videos(self, dir_path, max_depth=5, current_depth=0):
        """
        Recursively check if a directory or its subdirectories contain video files
        Returns: (has_videos, folder_count, video_file_count, total_size)
        """
        if current_depth >= max_depth:
            return False, 0, 0, 0
        
        has_videos = False
        folder_count = 0
        video_file_count = 0
        total_size = 0
        items_processed = 0
        max_items_per_dir = 200  # Limit items per directory to prevent crashes
        
        try:
            with os.scandir(dir_path) as entries:
                for entry in entries:
                    items_processed += 1
                    if items_processed > max_items_per_dir:
                        break
                    
                    try:
                        if entry.is_dir(follow_symlinks=False):
                            folder_count += 1
                            # Recursively check subdirectory
                            sub_has_videos, sub_folders, sub_files, sub_size = self.check_directory_for_videos(
                                entry.path, max_depth, current_depth + 1
                            )
                            if sub_has_videos:
                                has_videos = True
                                video_file_count += sub_files
                                total_size += sub_size
                                
                        elif entry.is_file(follow_symlinks=False):
                            if self.parent_widget.is_video_file(Path(entry.name)):
                                has_videos = True
                                video_file_count += 1
                                try:
                                    total_size += entry.stat().st_size
                                except (OSError, PermissionError):
                                    pass
                                    
                    except (PermissionError, OSError):
                        # Skip files/directories we can't access
                        continue
                        
        except (PermissionError, OSError):
            # Can't access this directory
            pass
            
        return has_videos, folder_count, video_file_count, total_size

    def keyPressEvent(self, event):
        """Handle key press events"""
        if event.key() == Qt.Key_Space:
            if self.current_file and hasattr(self, 'duration') and self.duration > 0:
                # Get current position
                current_pos = self.get_current_position()
                if current_pos >= 0:
                    self.add_ab_marker(current_pos)
                event.accept()
                return
        super().keyPressEvent(event)
    
    def get_current_position(self):
        """Get current playback position"""
        if self.use_vlc and hasattr(self, 'vlc_player'):
            return self.vlc_player.get_time()
        else:
            return self.media_player.position()
    
    def add_ab_marker(self, position):
        """Add A or B marker at current position"""
        marker_type = 'A' if not self.current_ab_mode else 'B'
        
        if marker_type == 'A':
            # Add A marker
            pair_id = self.marker_pair_id
            self.ab_markers.append((position, 'A', pair_id))
            self.current_ab_mode = True
            print(f"Added A marker at {self.format_time(position)} (Pair {pair_id})")
        else:
            # Add B marker and complete the pair
            if len(self.ab_markers) > 0:
                last_marker = self.ab_markers[-1]
                if last_marker[1] == 'A':  # Last marker was A
                    pair_id = last_marker[2]
                    self.ab_markers.append((position, 'B', pair_id))
                    self.marker_pair_id += 1
                    self.current_ab_mode = False
                    print(f"Added B marker at {self.format_time(position)} (Pair {pair_id})")
                else:
                    # Last marker was B, start new pair
                    pair_id = self.marker_pair_id
                    self.ab_markers.append((position, 'A', pair_id))
                    self.current_ab_mode = True
                    print(f"Added A marker at {self.format_time(position)} (Pair {pair_id})")
            else:
                # No markers exist, add A marker
                pair_id = self.marker_pair_id
                self.ab_markers.append((position, 'A', pair_id))
                self.current_ab_mode = True
                print(f"Added A marker at {self.format_time(position)} (Pair {pair_id})")
        
        self.update_seek_bar_markers()
    
    def toggle_ab_repeat(self, checked):
        """Toggle A-B repeat mode"""
        self.ab_repeat_enabled = checked
        print(f"A-B Repeat: {'ON' if checked else 'OFF'}")
    
    def update_seek_bar_markers(self):
        """Update seek bar to show markers"""
        # This will be called to refresh the markers on the seek bar
        # The actual drawing will be handled in paintEvent of custom seek bar
        if hasattr(self, 'seek_bar'):
            self.seek_bar.update()
    
    def remove_ab_pair(self, pair_id):
        """Remove both A and B markers of a pair"""
        self.ab_markers = [marker for marker in self.ab_markers if marker[2] != pair_id]
        print(f"Removed A-B pair {pair_id}")
        self.update_seek_bar_markers()
        
        # If we removed the current incomplete pair, reset mode
        if any(marker[2] == pair_id and marker[1] == 'A' for marker in self.ab_markers):
            if not any(marker[2] == pair_id and marker[1] == 'B' for marker in self.ab_markers):
                self.current_ab_mode = False
    
    def seek_to_marker(self, position):
        """Seek to marker position and start playing"""
        if self.use_vlc and hasattr(self, 'vlc_player'):
            try:
                if hasattr(self, 'duration') and self.duration > 0:
                    vlc_position = position / self.duration
                    self.vlc_player.set_position(vlc_position)
                    self.vlc_player.play()
                    self.play_button.setText("⏸")
            except:
                pass
        else:
            try:
                self.media_player.setPosition(position)
                self.media_player.play()
                self.play_button.setText("⏸")
            except:
                pass
    
    def check_ab_repeat(self):
        """Check if we need to loop back to A marker"""
        if not self.ab_repeat_enabled or not self.ab_markers:
            return
            
        current_pos = self.get_current_position()
        
        # Find completed A-B pairs and check if we've passed B marker
        pairs = {}
        for pos, marker_type, pair_id in self.ab_markers:
            if pair_id not in pairs:
                pairs[pair_id] = {}
            pairs[pair_id][marker_type] = pos
        
        for pair_id, markers in pairs.items():
            if 'A' in markers and 'B' in markers:
                a_pos, b_pos = markers['A'], markers['B']
                # Ensure A comes before B
                if a_pos > b_pos:
                    a_pos, b_pos = b_pos, a_pos
                
                # Check if current position is past B marker
                if a_pos <= current_pos <= b_pos + 500:  # 500ms tolerance
                    if current_pos >= b_pos - 100:  # Near B marker
                        print(f"A-B Repeat: Jumping back to A marker (Pair {pair_id})")
                        self.seek_to_marker(a_pos)
                        break

if __name__ == "__main__":
    app = QApplication(sys.argv)
    player = VideoPlayer()
    player.show()
    sys.exit(app.exec_())