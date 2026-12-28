"""Verify the two rows of (36a). Requires Python 3 and a C++17 compiler with __int128."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json
import re

HERE = Path(__file__).resolve().parent

def reject(*args):
    raise ValueError("unexpected JSON token")

def object_no_duplicates(pairs):
    if len(dict(pairs)) != len(pairs):
        reject()
    return dict(pairs)

def checked_input(raw):
    obj = json.loads(raw, object_pairs_hook=object_no_duplicates,
                     parse_float=reject, parse_constant=reject)
    if type(obj) is not dict or set(obj) != {"rows", "face_factor", "face", "box"}:
        reject()
    if obj["rows"] != [[1, 5, 7, 4], [3, 10, 11, 10]] or obj["face_factor"] != [49, 50]:
        reject()
    if any(type(x) is not int for row in obj["rows"] for x in row):
        reject()
    trees = [obj["face"], obj["box"]]
    for s in trees:
        if type(s) is not str or re.fullmatch(r"[a-oXYZ.]+", s) is None:
            reject()
    return ("\n".join(trees) + "\n").encode("ascii")

def main():
    data = checked_input((HERE/"data.json").read_text("ascii"))
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/"check"
        run(["c++", "-std=c++17", "-O3", "-ftrapv", str(HERE/"check.cpp"), "-o", str(exe)], check=True)
        run([str(exe)], input=data, check=True)

if __name__ == "__main__":
    main()
