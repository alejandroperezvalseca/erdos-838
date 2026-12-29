"""Read the two trees and the multipliers in verification order."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import tempfile

raw = Path(__file__).with_name("data.json").read_bytes()
if hashlib.sha256(raw).hexdigest() != \
        "ec71d97f783f735526ce8de27dead157d2595bbb0c180b3badd1743539ac8383":
    raise ValueError("unexpected data")
data = json.loads(raw)
if set(data) != {"rows", "face_factor", "face", "box", "corr"} or \
        data["face_factor"] != [49, 50] or data["rows"] != [[1, 40, 66, 5]]:
    raise ValueError("unexpected metadata")
expected = """face leaves 2705 analytic 74 cells 33678272 margin/norm 342 / 33554432 counts 2098 145 113 159 190
box leaves 14296 analytic 225 cells 218736192 margin/norm 338 / 33554432 counts 3518 1032 1141 2109 6496
checked additive test m=1/40 a=66/5
"""
with tempfile.TemporaryDirectory() as work:
    binary = Path(work)/'check'
    subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++17',
                    Path(__file__).with_name('check.cpp'), '-o', binary], check=True)
    result = subprocess.run([binary], text=True, check=True, stdout=subprocess.PIPE,
                            input=data['corr']+'\n'+data['face']+'\n'+data['box']+'\n')
    print(result.stdout, end='')
    if result.stdout != expected:
        raise ValueError('Unexpected margin or leaf counts')
