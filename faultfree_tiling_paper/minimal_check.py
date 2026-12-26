"""系 1.5 (面積が最小の盤面) と総当たりの突き合わせ。証明ではない。
使い方: python3 minimal_check.py a b
面積が 3ab(ab+a+b) 以下の盤面 (m <= n) をすべて総当たりで調べ、
ブロックを 2 枚以上使う切れ目のない敷き詰めをもつものを列挙する。"""
import os, sys
sys.stdout.reconfigure(encoding='utf-8'); sys.stderr.reconfigure(encoding='utf-8')   # 表示は、端末の文字コードによらず UTF-8 にする
from math import gcd
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'brick_faultfree_lean', 'scripts'))
sys.argv, args = sys.argv[:1], sys.argv[1:]
from crosscheck import exists_ff

def small_boards(a, b, bound):
    """面積 bound 以下で、2 枚以上の切れ目のない敷き詰めをもつ盤面と、調べた盤面の数"""
    found, tried = [], 0
    for m in range(1, bound + 1):
        for n in range(m, bound // m + 1):
            tried += 1
            if m * n % (a * b) or m * n == a * b:
                continue                      # 面積が合わない / 一枚だけ
            if exists_ff(a, b, n, m):         # 行数 n, 列数 m (狭いほうを列に)
                found.append((m, n))
    return found, tried

if len(args) != 2: sys.exit('使い方: python3 minimal_check.py a b')
a, b = map(int, args)
if gcd(a, b) != 1 or a == b: sys.exit('系 1.5 の仮定 (a, b は互いに素で a と b は異なる) を満たさない組には使えない')
c, s = a * b, a * b + a + b
found, tried = small_boards(a, b, 3 * c * s)
ok = found == [tuple(sorted((3 * c, s)))]
print(f'{a}x{b}: 面積 {3*c*s} 以下の {tried} 盤面、存在 {found}、系 1.5 と{"一致" if ok else "食い違い"}')
# 陰性対照: 誤った主張「面積の最小は (2ab+a)(2ab+b)」を同じ比較にかける (a, b >= 2 なら食い違うはず)
wrong = found == [tuple(sorted((2 * c + a, 2 * c + b)))]
if a > 1 and b > 1:                           # a = 1 では誤った主張の盤面が正しい盤面と同じになる
    print(f'  陰性対照 (最小を {2*c+a}x{2*c+b} とする誤り): {"一致" if wrong else "食い違いを検出"}')
sys.exit(0 if ok else 1)
