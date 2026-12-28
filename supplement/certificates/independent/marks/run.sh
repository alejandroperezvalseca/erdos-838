#!/usr/bin/env bash
# Build and verify in a new directory. No saved result is reused.
set -euo pipefail
if [[ $# != 1 || -z "$1" ]]; then
    echo 'Usage: bash run.sh NEW_DIRECTORY' >&2
    exit 2
fi
src=$(cd "$(dirname "$0")" && pwd)
mkdir -- "$1"
cd -- "$1"
cp "$src"/{compilar,entradas.py,filas.cpp,pruebas.py,contraste.py,verificar.py,suplemento.py,run.sh} .
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 BLIS_NUM_THREADS=1 OMP_NUM_THREADS=1 TMPDIR="$PWD"
bash compilar
python3 -I -B pruebas.py
python3 -I -B contraste.py
python3 -I -B -u suplemento.py completo primary supplement first.json
python3 -I -B -u suplemento.py auditar primary supplement first.json
echo 'PASS: full independent check of 95 marks, including Section 12.3.'
