@echo off
cd /d "%~dp0"
rem pyshp / Pillow 가 깔린 Python 3.14 로 실행 (PATH 의 python 이 3.13 으로 바뀌어도 동작)
py -3.14 label_maker.py %1
pause
