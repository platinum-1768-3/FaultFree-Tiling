#!/usr/bin/env python3
"""このフォルダの BrickFaultFree (写し) が、もとの ../brick_faultfree_lean のものと同じ内容かを確かめる。

使い方: python3 tools/check_vendor.py [もとのフォルダ]   (省略すると ../brick_faultfree_lean)
"""
import hashlib, os, sys
sys.stdout.reconfigure(encoding='utf-8'); sys.stderr.reconfigure(encoding='utf-8')   # 表示は、端末の文字コードによらず UTF-8 にする

here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
orig = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "..", "brick_faultfree_lean")

def files(root):
    out = {"BrickFaultFree.lean": os.path.join(root, "BrickFaultFree.lean")}
    d = os.path.join(root, "BrickFaultFree")
    for f in sorted(os.listdir(d)):
        if f.endswith(".lean"): out["BrickFaultFree/" + f] = os.path.join(d, f)
    return out

def sha(p): return hashlib.sha256(open(p, "rb").read()).hexdigest()

A, B = files(here), files(orig)
bad = [k for k in sorted(set(A) | set(B)) if k not in A or k not in B or sha(A[k]) != sha(B[k])]
if bad:
    print("違いがあるファイル:", ", ".join(bad)); sys.exit(1)
print(f"{len(A)} 個のファイルが、もとのフォルダのものと一致した。")
