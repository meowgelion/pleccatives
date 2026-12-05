"""run a .gp file through the pari library (for machines without the gp binary)
    pip install cypari2 && python3 run.py models.gp"""
import sys, cypari2
gp = cypari2.Pari()
gp(f'read("{sys.argv[1] if len(sys.argv) > 1 else "models.gp"}")')
