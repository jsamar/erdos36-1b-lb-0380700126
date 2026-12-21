#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Checking SHA-256 of compressed certificate ==="
echo "26b170574d0cc05e83eaa03da58d9516bfe2dba138988579380762948d9a75c8  c1b_lb_0380700126_h24.json.xz" | sha256sum -c -

echo "=== 2. Running 100% pure-Python stdlib zero-float H24 verifier ==="
python3 verify_c1b_lb_9d_h24.py c1b_lb_0380700126_h24.json.xz
