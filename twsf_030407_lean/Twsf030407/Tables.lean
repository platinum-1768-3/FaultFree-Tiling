import Twsf030407.Check

/-!
# 図と表に描かれた敷き詰めの検査

このファイルは `tools/gen_tables.py` が書き出したもので、手では直さない。

* 表三 (1×2)、表四 (1×3)、表五 (1×4)、表六 (2×3) の敷き詰めは、日本語訳を作るときに原本の画像から
  ブロックの配置を読み取ったもの (`tools/tilings.json`)。
* 図六・図八 (5×6)、図七 (6×8) は、日本語訳の図のプログラムに書かれた配置。
* 図三十九・図四十一と、図四十二〜四十五の差し込んだあとの配置は、`a = 4`, `b = 9` で描いた日本語訳の図の配置。

どれも、ブロックの一覧が敷き詰めであり、貫通線がないことを、`Check.lean` の検査関数で確かめる。
ブロックは `⟨行, 列, 向き⟩` で、向きが `true` なら縦置き (縦 `b`・横 `a`)、`false` なら横置き。
-/

namespace Twsf

open BrickFaultFree

/-- 図六・図八: `1×2` ブロックによる `5×6` の貫通線のない長方形。 -/
def fig8 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 5, true⟩, ⟨1, 0, true⟩, ⟨1, 1, true⟩,
    ⟨1, 3, false⟩, ⟨2, 2, false⟩, ⟨2, 4, true⟩, ⟨2, 5, true⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩,
    ⟨3, 3, true⟩, ⟨4, 1, false⟩, ⟨4, 4, false⟩]

theorem fig8_ok : IsTiling 1 2 5 6 fig8.toFinset ∧ FaultFree 1 2 5 6 fig8.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 図七: `1×2` ブロックによる `6×8` の貫通線のない長方形。 -/
def fig7 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 5, true⟩, ⟨0, 6, false⟩, ⟨1, 0, true⟩,
    ⟨1, 1, true⟩, ⟨1, 3, false⟩, ⟨1, 6, false⟩, ⟨2, 2, false⟩, ⟨2, 4, false⟩, ⟨2, 6, true⟩,
    ⟨2, 7, true⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 3, true⟩, ⟨3, 4, false⟩, ⟨4, 1, false⟩,
    ⟨4, 4, true⟩, ⟨4, 5, false⟩, ⟨4, 7, true⟩, ⟨5, 0, false⟩, ⟨5, 2, false⟩, ⟨5, 5, false⟩]

theorem fig7_ok : IsTiling 1 2 6 8 fig7.toFinset ∧ FaultFree 1 2 6 8 fig7.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `5×6` (`1×2` ブロック)。 -/
def t3_5x6 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨1, 2, true⟩, ⟨1, 3, false⟩,
    ⟨1, 5, true⟩, ⟨2, 0, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩,
    ⟨3, 5, true⟩, ⟨4, 1, false⟩, ⟨4, 3, false⟩]

theorem t3_5x6_ok : IsTiling 1 2 5 6 t3_5x6.toFinset ∧ FaultFree 1 2 5 6 t3_5x6.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `5×8` (`1×2` ブロック)。 -/
def t3_5x8 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨0, 6, false⟩, ⟨1, 2, true⟩,
    ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, true⟩, ⟨2, 0, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩,
    ⟨2, 5, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨4, 1, false⟩,
    ⟨4, 3, false⟩, ⟨4, 6, false⟩]

theorem t3_5x8_ok : IsTiling 1 2 5 8 t3_5x8.toFinset ∧ FaultFree 1 2 5 8 t3_5x8.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `5×10` (`1×2` ブロック)。 -/
def t3_5x10 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨0, 6, false⟩, ⟨0, 8, false⟩,
    ⟨1, 2, true⟩, ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, false⟩, ⟨1, 9, true⟩, ⟨2, 0, false⟩,
    ⟨2, 3, true⟩, ⟨2, 4, true⟩, ⟨2, 5, false⟩, ⟨2, 7, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩,
    ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨3, 8, false⟩, ⟨4, 1, false⟩, ⟨4, 3, false⟩, ⟨4, 6, false⟩,
    ⟨4, 8, false⟩]

theorem t3_5x10_ok : IsTiling 1 2 5 10 t3_5x10.toFinset ∧ FaultFree 1 2 5 10 t3_5x10.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `5×12` (`1×2` ブロック)。 -/
def t3_5x12 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨0, 6, false⟩, ⟨0, 8, false⟩,
    ⟨0, 10, false⟩, ⟨1, 2, true⟩, ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, false⟩, ⟨1, 9, false⟩,
    ⟨1, 11, true⟩, ⟨2, 0, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩, ⟨2, 5, false⟩, ⟨2, 7, false⟩,
    ⟨2, 9, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨3, 8, false⟩,
    ⟨3, 10, false⟩, ⟨4, 1, false⟩, ⟨4, 3, false⟩, ⟨4, 6, false⟩, ⟨4, 8, false⟩, ⟨4, 10, false⟩]

theorem t3_5x12_ok : IsTiling 1 2 5 12 t3_5x12.toFinset ∧ FaultFree 1 2 5 12 t3_5x12.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `5×14` (`1×2` ブロック)。 -/
def t3_5x14 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨0, 6, false⟩, ⟨0, 8, false⟩,
    ⟨0, 10, false⟩, ⟨0, 12, false⟩, ⟨1, 2, true⟩, ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, false⟩,
    ⟨1, 9, false⟩, ⟨1, 11, false⟩, ⟨1, 13, true⟩, ⟨2, 0, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩,
    ⟨2, 5, false⟩, ⟨2, 7, false⟩, ⟨2, 9, false⟩, ⟨2, 11, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩,
    ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨3, 8, false⟩, ⟨3, 10, false⟩, ⟨3, 12, false⟩, ⟨4, 1, false⟩,
    ⟨4, 3, false⟩, ⟨4, 6, false⟩, ⟨4, 8, false⟩, ⟨4, 10, false⟩, ⟨4, 12, false⟩]

theorem t3_5x14_ok : IsTiling 1 2 5 14 t3_5x14.toFinset ∧ FaultFree 1 2 5 14 t3_5x14.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `6×5` (`1×2` ブロック)。 -/
def t3_6x5 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨1, 0, true⟩, ⟨1, 1, true⟩, ⟨1, 3, false⟩,
    ⟨2, 2, false⟩, ⟨2, 4, true⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 3, true⟩, ⟨4, 1, false⟩,
    ⟨4, 4, true⟩, ⟨5, 0, false⟩, ⟨5, 2, false⟩]

theorem t3_6x5_ok : IsTiling 1 2 6 5 t3_6x5.toFinset ∧ FaultFree 1 2 6 5 t3_6x5.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `6×7` (`1×2` ブロック)。 -/
def t3_6x7 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 5, false⟩, ⟨1, 0, true⟩, ⟨1, 1, true⟩,
    ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨2, 2, false⟩, ⟨2, 4, false⟩, ⟨2, 6, true⟩, ⟨3, 0, true⟩,
    ⟨3, 1, false⟩, ⟨3, 3, true⟩, ⟨3, 4, false⟩, ⟨4, 1, false⟩, ⟨4, 4, true⟩, ⟨4, 5, false⟩,
    ⟨5, 0, false⟩, ⟨5, 2, false⟩, ⟨5, 5, false⟩]

theorem t3_6x7_ok : IsTiling 1 2 6 7 t3_6x7.toFinset ∧ FaultFree 1 2 6 7 t3_6x7.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `6×8` (`1×2` ブロック)。 -/
def t3_6x8 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 5, true⟩, ⟨0, 6, false⟩, ⟨1, 0, true⟩,
    ⟨1, 1, true⟩, ⟨1, 3, false⟩, ⟨1, 6, false⟩, ⟨2, 2, false⟩, ⟨2, 4, false⟩, ⟨2, 6, true⟩,
    ⟨2, 7, true⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 3, true⟩, ⟨3, 4, false⟩, ⟨4, 1, false⟩,
    ⟨4, 4, true⟩, ⟨4, 5, false⟩, ⟨4, 7, true⟩, ⟨5, 0, false⟩, ⟨5, 2, false⟩, ⟨5, 5, false⟩]

theorem t3_6x8_ok : IsTiling 1 2 6 8 t3_6x8.toFinset ∧ FaultFree 1 2 6 8 t3_6x8.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `6×9` (`1×2` ブロック)。 -/
def t3_6x9 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 5, false⟩, ⟨0, 7, false⟩, ⟨1, 0, true⟩,
    ⟨1, 1, true⟩, ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, false⟩, ⟨2, 2, false⟩, ⟨2, 4, false⟩,
    ⟨2, 6, false⟩, ⟨2, 8, true⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 3, true⟩, ⟨3, 4, false⟩,
    ⟨3, 6, false⟩, ⟨4, 1, false⟩, ⟨4, 4, true⟩, ⟨4, 5, false⟩, ⟨4, 7, false⟩, ⟨5, 0, false⟩,
    ⟨5, 2, false⟩, ⟨5, 5, false⟩, ⟨5, 7, false⟩]

theorem t3_6x9_ok : IsTiling 1 2 6 9 t3_6x9.toFinset ∧ FaultFree 1 2 6 9 t3_6x9.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `6×10` (`1×2` ブロック)。 -/
def t3_6x10 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 5, true⟩, ⟨0, 6, false⟩, ⟨0, 8, false⟩,
    ⟨1, 0, true⟩, ⟨1, 1, true⟩, ⟨1, 3, false⟩, ⟨1, 6, false⟩, ⟨1, 8, false⟩, ⟨2, 2, false⟩,
    ⟨2, 4, false⟩, ⟨2, 6, true⟩, ⟨2, 7, false⟩, ⟨2, 9, true⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩,
    ⟨3, 3, true⟩, ⟨3, 4, false⟩, ⟨3, 7, false⟩, ⟨4, 1, false⟩, ⟨4, 4, true⟩, ⟨4, 5, false⟩,
    ⟨4, 7, true⟩, ⟨4, 8, false⟩, ⟨5, 0, false⟩, ⟨5, 2, false⟩, ⟨5, 5, false⟩, ⟨5, 8, false⟩]

theorem t3_6x10_ok : IsTiling 1 2 6 10 t3_6x10.toFinset ∧ FaultFree 1 2 6 10 t3_6x10.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `6×11` (`1×2` ブロック)。 -/
def t3_6x11 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 5, false⟩, ⟨0, 7, false⟩, ⟨0, 9, false⟩,
    ⟨1, 0, true⟩, ⟨1, 1, true⟩, ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, false⟩, ⟨1, 9, false⟩,
    ⟨2, 2, false⟩, ⟨2, 4, false⟩, ⟨2, 6, false⟩, ⟨2, 8, false⟩, ⟨2, 10, true⟩, ⟨3, 0, true⟩,
    ⟨3, 1, false⟩, ⟨3, 3, true⟩, ⟨3, 4, false⟩, ⟨3, 6, false⟩, ⟨3, 8, false⟩, ⟨4, 1, false⟩,
    ⟨4, 4, true⟩, ⟨4, 5, false⟩, ⟨4, 7, false⟩, ⟨4, 9, false⟩, ⟨5, 0, false⟩, ⟨5, 2, false⟩,
    ⟨5, 5, false⟩, ⟨5, 7, false⟩, ⟨5, 9, false⟩]

theorem t3_6x11_ok : IsTiling 1 2 6 11 t3_6x11.toFinset ∧ FaultFree 1 2 6 11 t3_6x11.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `7×6` (`1×2` ブロック)。 -/
def t3_7x6 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨1, 2, true⟩, ⟨1, 3, false⟩,
    ⟨1, 5, true⟩, ⟨2, 0, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩,
    ⟨3, 5, true⟩, ⟨4, 1, true⟩, ⟨4, 2, true⟩, ⟨4, 3, false⟩, ⟨5, 0, true⟩, ⟨5, 3, true⟩,
    ⟨5, 4, true⟩, ⟨5, 5, true⟩, ⟨6, 1, false⟩]

theorem t3_7x6_ok : IsTiling 1 2 7 6 t3_7x6.toFinset ∧ FaultFree 1 2 7 6 t3_7x6.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `7×8` (`1×2` ブロック)。 -/
def t3_7x8 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨0, 6, false⟩, ⟨1, 2, true⟩,
    ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, true⟩, ⟨2, 0, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩,
    ⟨2, 5, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨4, 1, true⟩,
    ⟨4, 2, true⟩, ⟨4, 3, false⟩, ⟨4, 6, false⟩, ⟨5, 0, true⟩, ⟨5, 3, true⟩, ⟨5, 4, true⟩,
    ⟨5, 5, true⟩, ⟨5, 6, true⟩, ⟨5, 7, true⟩, ⟨6, 1, false⟩]

theorem t3_7x8_ok : IsTiling 1 2 7 8 t3_7x8.toFinset ∧ FaultFree 1 2 7 8 t3_7x8.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `7×10` (`1×2` ブロック)。 -/
def t3_7x10 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨0, 6, false⟩, ⟨0, 8, false⟩,
    ⟨1, 2, true⟩, ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, false⟩, ⟨1, 9, true⟩, ⟨2, 0, false⟩,
    ⟨2, 3, true⟩, ⟨2, 4, true⟩, ⟨2, 5, false⟩, ⟨2, 7, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩,
    ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨3, 8, false⟩, ⟨4, 1, true⟩, ⟨4, 2, true⟩, ⟨4, 3, false⟩,
    ⟨4, 6, false⟩, ⟨4, 8, false⟩, ⟨5, 0, true⟩, ⟨5, 3, true⟩, ⟨5, 4, true⟩, ⟨5, 5, true⟩,
    ⟨5, 6, true⟩, ⟨5, 7, true⟩, ⟨5, 8, true⟩, ⟨5, 9, true⟩, ⟨6, 1, false⟩]

theorem t3_7x10_ok : IsTiling 1 2 7 10 t3_7x10.toFinset ∧ FaultFree 1 2 7 10 t3_7x10.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `7×12` (`1×2` ブロック)。 -/
def t3_7x12 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨0, 6, false⟩, ⟨0, 8, false⟩,
    ⟨0, 10, false⟩, ⟨1, 2, true⟩, ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, false⟩, ⟨1, 9, false⟩,
    ⟨1, 11, true⟩, ⟨2, 0, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩, ⟨2, 5, false⟩, ⟨2, 7, false⟩,
    ⟨2, 9, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨3, 8, false⟩,
    ⟨3, 10, false⟩, ⟨4, 1, true⟩, ⟨4, 2, true⟩, ⟨4, 3, false⟩, ⟨4, 6, false⟩, ⟨4, 8, false⟩,
    ⟨4, 10, false⟩, ⟨5, 0, true⟩, ⟨5, 3, true⟩, ⟨5, 4, true⟩, ⟨5, 5, true⟩, ⟨5, 6, true⟩,
    ⟨5, 7, true⟩, ⟨5, 8, true⟩, ⟨5, 9, true⟩, ⟨5, 10, true⟩, ⟨5, 11, true⟩, ⟨6, 1, false⟩]

theorem t3_7x12_ok : IsTiling 1 2 7 12 t3_7x12.toFinset ∧ FaultFree 1 2 7 12 t3_7x12.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `7×14` (`1×2` ブロック)。 -/
def t3_7x14 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨0, 6, false⟩, ⟨0, 8, false⟩,
    ⟨0, 10, false⟩, ⟨0, 12, false⟩, ⟨1, 2, true⟩, ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, false⟩,
    ⟨1, 9, false⟩, ⟨1, 11, false⟩, ⟨1, 13, true⟩, ⟨2, 0, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩,
    ⟨2, 5, false⟩, ⟨2, 7, false⟩, ⟨2, 9, false⟩, ⟨2, 11, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩,
    ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨3, 8, false⟩, ⟨3, 10, false⟩, ⟨3, 12, false⟩, ⟨4, 1, true⟩,
    ⟨4, 2, true⟩, ⟨4, 3, false⟩, ⟨4, 6, false⟩, ⟨4, 8, false⟩, ⟨4, 10, false⟩, ⟨4, 12, false⟩,
    ⟨5, 0, true⟩, ⟨5, 3, true⟩, ⟨5, 4, true⟩, ⟨5, 5, true⟩, ⟨5, 6, true⟩, ⟨5, 7, true⟩,
    ⟨5, 8, true⟩, ⟨5, 9, true⟩, ⟨5, 10, true⟩, ⟨5, 11, true⟩, ⟨5, 12, true⟩, ⟨5, 13, true⟩,
    ⟨6, 1, false⟩]

theorem t3_7x14_ok : IsTiling 1 2 7 14 t3_7x14.toFinset ∧ FaultFree 1 2 7 14 t3_7x14.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `8×5` (`1×2` ブロック)。 -/
def t3_8x5 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨1, 0, true⟩, ⟨1, 1, true⟩, ⟨1, 3, false⟩,
    ⟨2, 2, false⟩, ⟨2, 4, true⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 3, true⟩, ⟨4, 1, false⟩,
    ⟨4, 4, true⟩, ⟨5, 0, false⟩, ⟨5, 2, true⟩, ⟨5, 3, true⟩, ⟨6, 0, true⟩, ⟨6, 1, true⟩,
    ⟨6, 4, true⟩, ⟨7, 2, false⟩]

theorem t3_8x5_ok : IsTiling 1 2 8 5 t3_8x5.toFinset ∧ FaultFree 1 2 8 5 t3_8x5.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `8×6` (`1×2` ブロック)。 -/
def t3_8x6 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 3, false⟩, ⟨0, 5, true⟩, ⟨1, 1, true⟩, ⟨1, 2, true⟩,
    ⟨1, 3, false⟩, ⟨2, 0, true⟩, ⟨2, 3, true⟩, ⟨2, 4, false⟩, ⟨3, 1, false⟩, ⟨3, 4, true⟩,
    ⟨3, 5, true⟩, ⟨4, 0, false⟩, ⟨4, 2, true⟩, ⟨4, 3, true⟩, ⟨5, 0, true⟩, ⟨5, 1, true⟩,
    ⟨5, 4, false⟩, ⟨6, 2, false⟩, ⟨6, 4, true⟩, ⟨6, 5, true⟩, ⟨7, 0, false⟩, ⟨7, 2, false⟩]

theorem t3_8x6_ok : IsTiling 1 2 8 6 t3_8x6.toFinset ∧ FaultFree 1 2 8 6 t3_8x6.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `8×7` (`1×2` ブロック)。 -/
def t3_8x7 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 5, false⟩, ⟨1, 0, true⟩, ⟨1, 1, true⟩,
    ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨2, 2, false⟩, ⟨2, 4, false⟩, ⟨2, 6, true⟩, ⟨3, 0, true⟩,
    ⟨3, 1, false⟩, ⟨3, 3, true⟩, ⟨3, 4, false⟩, ⟨4, 1, false⟩, ⟨4, 4, true⟩, ⟨4, 5, false⟩,
    ⟨5, 0, false⟩, ⟨5, 2, true⟩, ⟨5, 3, true⟩, ⟨5, 5, false⟩, ⟨6, 0, true⟩, ⟨6, 1, true⟩,
    ⟨6, 4, true⟩, ⟨6, 5, true⟩, ⟨6, 6, true⟩, ⟨7, 2, false⟩]

theorem t3_8x7_ok : IsTiling 1 2 8 7 t3_8x7.toFinset ∧ FaultFree 1 2 8 7 t3_8x7.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `8×8` (`1×2` ブロック)。 -/
def t3_8x8 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 3, false⟩, ⟨0, 5, true⟩, ⟨0, 6, false⟩, ⟨1, 1, true⟩,
    ⟨1, 2, true⟩, ⟨1, 3, false⟩, ⟨1, 6, false⟩, ⟨2, 0, true⟩, ⟨2, 3, true⟩, ⟨2, 4, false⟩,
    ⟨2, 6, false⟩, ⟨3, 1, false⟩, ⟨3, 4, true⟩, ⟨3, 5, false⟩, ⟨3, 7, true⟩, ⟨4, 0, false⟩,
    ⟨4, 2, true⟩, ⟨4, 3, true⟩, ⟨4, 5, false⟩, ⟨5, 0, true⟩, ⟨5, 1, true⟩, ⟨5, 4, false⟩,
    ⟨5, 6, false⟩, ⟨6, 2, false⟩, ⟨6, 4, true⟩, ⟨6, 5, true⟩, ⟨6, 6, false⟩, ⟨7, 0, false⟩,
    ⟨7, 2, false⟩, ⟨7, 6, false⟩]

theorem t3_8x8_ok : IsTiling 1 2 8 8 t3_8x8.toFinset ∧ FaultFree 1 2 8 8 t3_8x8.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `8×9` (`1×2` ブロック)。 -/
def t3_8x9 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 5, false⟩, ⟨0, 7, false⟩, ⟨1, 0, true⟩,
    ⟨1, 1, true⟩, ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, false⟩, ⟨2, 2, false⟩, ⟨2, 4, false⟩,
    ⟨2, 6, false⟩, ⟨2, 8, true⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 3, true⟩, ⟨3, 4, false⟩,
    ⟨3, 6, false⟩, ⟨4, 1, false⟩, ⟨4, 4, true⟩, ⟨4, 5, false⟩, ⟨4, 7, false⟩, ⟨5, 0, false⟩,
    ⟨5, 2, true⟩, ⟨5, 3, true⟩, ⟨5, 5, false⟩, ⟨5, 7, false⟩, ⟨6, 0, true⟩, ⟨6, 1, true⟩,
    ⟨6, 4, true⟩, ⟨6, 5, true⟩, ⟨6, 6, true⟩, ⟨6, 7, true⟩, ⟨6, 8, true⟩, ⟨7, 2, false⟩]

theorem t3_8x9_ok : IsTiling 1 2 8 9 t3_8x9.toFinset ∧ FaultFree 1 2 8 9 t3_8x9.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `8×10` (`1×2` ブロック)。 -/
def t3_8x10 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 3, false⟩, ⟨0, 5, true⟩, ⟨0, 6, false⟩, ⟨0, 8, false⟩,
    ⟨1, 1, true⟩, ⟨1, 2, true⟩, ⟨1, 3, false⟩, ⟨1, 6, false⟩, ⟨1, 8, false⟩, ⟨2, 0, true⟩,
    ⟨2, 3, true⟩, ⟨2, 4, false⟩, ⟨2, 6, false⟩, ⟨2, 8, false⟩, ⟨3, 1, false⟩, ⟨3, 4, true⟩,
    ⟨3, 5, false⟩, ⟨3, 7, false⟩, ⟨3, 9, true⟩, ⟨4, 0, false⟩, ⟨4, 2, true⟩, ⟨4, 3, true⟩,
    ⟨4, 5, false⟩, ⟨4, 7, false⟩, ⟨5, 0, true⟩, ⟨5, 1, true⟩, ⟨5, 4, false⟩, ⟨5, 6, false⟩,
    ⟨5, 8, false⟩, ⟨6, 2, false⟩, ⟨6, 4, true⟩, ⟨6, 5, true⟩, ⟨6, 6, false⟩, ⟨6, 8, false⟩,
    ⟨7, 0, false⟩, ⟨7, 2, false⟩, ⟨7, 6, false⟩, ⟨7, 8, false⟩]

theorem t3_8x10_ok : IsTiling 1 2 8 10 t3_8x10.toFinset ∧ FaultFree 1 2 8 10 t3_8x10.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `9×6` (`1×2` ブロック)。 -/
def t3_9x6 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨1, 2, true⟩, ⟨1, 3, false⟩,
    ⟨1, 5, true⟩, ⟨2, 0, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩,
    ⟨3, 5, true⟩, ⟨4, 1, true⟩, ⟨4, 2, true⟩, ⟨4, 3, false⟩, ⟨5, 0, true⟩, ⟨5, 3, true⟩,
    ⟨5, 4, true⟩, ⟨5, 5, true⟩, ⟨6, 1, true⟩, ⟨6, 2, true⟩, ⟨7, 0, true⟩, ⟨7, 3, true⟩,
    ⟨7, 4, true⟩, ⟨7, 5, true⟩, ⟨8, 1, false⟩]

theorem t3_9x6_ok : IsTiling 1 2 9 6 t3_9x6.toFinset ∧ FaultFree 1 2 9 6 t3_9x6.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `9×8` (`1×2` ブロック)。 -/
def t3_9x8 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨0, 6, false⟩, ⟨1, 2, true⟩,
    ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, true⟩, ⟨2, 0, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩,
    ⟨2, 5, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨4, 1, true⟩,
    ⟨4, 2, true⟩, ⟨4, 3, false⟩, ⟨4, 6, false⟩, ⟨5, 0, true⟩, ⟨5, 3, true⟩, ⟨5, 4, true⟩,
    ⟨5, 5, true⟩, ⟨5, 6, true⟩, ⟨5, 7, true⟩, ⟨6, 1, true⟩, ⟨6, 2, true⟩, ⟨7, 0, true⟩,
    ⟨7, 3, true⟩, ⟨7, 4, true⟩, ⟨7, 5, true⟩, ⟨7, 6, true⟩, ⟨7, 7, true⟩, ⟨8, 1, false⟩]

theorem t3_9x8_ok : IsTiling 1 2 9 8 t3_9x8.toFinset ∧ FaultFree 1 2 9 8 t3_9x8.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `9×10` (`1×2` ブロック)。 -/
def t3_9x10 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨0, 6, false⟩, ⟨0, 8, false⟩,
    ⟨1, 2, true⟩, ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, false⟩, ⟨1, 9, true⟩, ⟨2, 0, false⟩,
    ⟨2, 3, true⟩, ⟨2, 4, true⟩, ⟨2, 5, false⟩, ⟨2, 7, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩,
    ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨3, 8, false⟩, ⟨4, 1, true⟩, ⟨4, 2, true⟩, ⟨4, 3, false⟩,
    ⟨4, 6, false⟩, ⟨4, 8, false⟩, ⟨5, 0, true⟩, ⟨5, 3, true⟩, ⟨5, 4, true⟩, ⟨5, 5, true⟩,
    ⟨5, 6, true⟩, ⟨5, 7, true⟩, ⟨5, 8, true⟩, ⟨5, 9, true⟩, ⟨6, 1, true⟩, ⟨6, 2, true⟩,
    ⟨7, 0, true⟩, ⟨7, 3, true⟩, ⟨7, 4, true⟩, ⟨7, 5, true⟩, ⟨7, 6, true⟩, ⟨7, 7, true⟩,
    ⟨7, 8, true⟩, ⟨7, 9, true⟩, ⟨8, 1, false⟩]

theorem t3_9x10_ok : IsTiling 1 2 9 10 t3_9x10.toFinset ∧ FaultFree 1 2 9 10 t3_9x10.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `9×12` (`1×2` ブロック)。 -/
def t3_9x12 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨0, 6, false⟩, ⟨0, 8, false⟩,
    ⟨0, 10, false⟩, ⟨1, 2, true⟩, ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, false⟩, ⟨1, 9, false⟩,
    ⟨1, 11, true⟩, ⟨2, 0, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩, ⟨2, 5, false⟩, ⟨2, 7, false⟩,
    ⟨2, 9, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨3, 8, false⟩,
    ⟨3, 10, false⟩, ⟨4, 1, true⟩, ⟨4, 2, true⟩, ⟨4, 3, false⟩, ⟨4, 6, false⟩, ⟨4, 8, false⟩,
    ⟨4, 10, false⟩, ⟨5, 0, true⟩, ⟨5, 3, true⟩, ⟨5, 4, true⟩, ⟨5, 5, true⟩, ⟨5, 6, true⟩,
    ⟨5, 7, true⟩, ⟨5, 8, true⟩, ⟨5, 9, true⟩, ⟨5, 10, true⟩, ⟨5, 11, true⟩, ⟨6, 1, true⟩,
    ⟨6, 2, true⟩, ⟨7, 0, true⟩, ⟨7, 3, true⟩, ⟨7, 4, true⟩, ⟨7, 5, true⟩, ⟨7, 6, true⟩,
    ⟨7, 7, true⟩, ⟨7, 8, true⟩, ⟨7, 9, true⟩, ⟨7, 10, true⟩, ⟨7, 11, true⟩, ⟨8, 1, false⟩]

theorem t3_9x12_ok : IsTiling 1 2 9 12 t3_9x12.toFinset ∧ FaultFree 1 2 9 12 t3_9x12.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `9×14` (`1×2` ブロック)。 -/
def t3_9x14 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨0, 6, false⟩, ⟨0, 8, false⟩,
    ⟨0, 10, false⟩, ⟨0, 12, false⟩, ⟨1, 2, true⟩, ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, false⟩,
    ⟨1, 9, false⟩, ⟨1, 11, false⟩, ⟨1, 13, true⟩, ⟨2, 0, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩,
    ⟨2, 5, false⟩, ⟨2, 7, false⟩, ⟨2, 9, false⟩, ⟨2, 11, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩,
    ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨3, 8, false⟩, ⟨3, 10, false⟩, ⟨3, 12, false⟩, ⟨4, 1, true⟩,
    ⟨4, 2, true⟩, ⟨4, 3, false⟩, ⟨4, 6, false⟩, ⟨4, 8, false⟩, ⟨4, 10, false⟩, ⟨4, 12, false⟩,
    ⟨5, 0, true⟩, ⟨5, 3, true⟩, ⟨5, 4, true⟩, ⟨5, 5, true⟩, ⟨5, 6, true⟩, ⟨5, 7, true⟩,
    ⟨5, 8, true⟩, ⟨5, 9, true⟩, ⟨5, 10, true⟩, ⟨5, 11, true⟩, ⟨5, 12, true⟩, ⟨5, 13, true⟩,
    ⟨6, 1, true⟩, ⟨6, 2, true⟩, ⟨7, 0, true⟩, ⟨7, 3, true⟩, ⟨7, 4, true⟩, ⟨7, 5, true⟩,
    ⟨7, 6, true⟩, ⟨7, 7, true⟩, ⟨7, 8, true⟩, ⟨7, 9, true⟩, ⟨7, 10, true⟩, ⟨7, 11, true⟩,
    ⟨7, 12, true⟩, ⟨7, 13, true⟩, ⟨8, 1, false⟩]

theorem t3_9x14_ok : IsTiling 1 2 9 14 t3_9x14.toFinset ∧ FaultFree 1 2 9 14 t3_9x14.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `10×5` (`1×2` ブロック)。 -/
def t3_10x5 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨1, 0, true⟩, ⟨1, 1, true⟩, ⟨1, 3, false⟩,
    ⟨2, 2, false⟩, ⟨2, 4, true⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 3, true⟩, ⟨4, 1, false⟩,
    ⟨4, 4, true⟩, ⟨5, 0, false⟩, ⟨5, 2, true⟩, ⟨5, 3, true⟩, ⟨6, 0, true⟩, ⟨6, 1, true⟩,
    ⟨6, 4, true⟩, ⟨7, 2, true⟩, ⟨7, 3, true⟩, ⟨8, 0, true⟩, ⟨8, 1, true⟩, ⟨8, 4, true⟩,
    ⟨9, 2, false⟩]

theorem t3_10x5_ok : IsTiling 1 2 10 5 t3_10x5.toFinset ∧ FaultFree 1 2 10 5 t3_10x5.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `10×6` (`1×2` ブロック)。 -/
def t3_10x6 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 3, false⟩, ⟨0, 5, true⟩, ⟨1, 1, true⟩, ⟨1, 2, true⟩,
    ⟨1, 3, false⟩, ⟨2, 0, true⟩, ⟨2, 3, true⟩, ⟨2, 4, false⟩, ⟨3, 1, false⟩, ⟨3, 4, true⟩,
    ⟨3, 5, true⟩, ⟨4, 0, false⟩, ⟨4, 2, true⟩, ⟨4, 3, true⟩, ⟨5, 0, true⟩, ⟨5, 1, true⟩,
    ⟨5, 4, false⟩, ⟨6, 2, false⟩, ⟨6, 4, true⟩, ⟨6, 5, true⟩, ⟨7, 0, false⟩, ⟨7, 2, true⟩,
    ⟨7, 3, true⟩, ⟨8, 0, true⟩, ⟨8, 1, true⟩, ⟨8, 4, true⟩, ⟨8, 5, true⟩, ⟨9, 2, false⟩]

theorem t3_10x6_ok : IsTiling 1 2 10 6 t3_10x6.toFinset ∧ FaultFree 1 2 10 6 t3_10x6.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `10×7` (`1×2` ブロック)。 -/
def t3_10x7 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 5, false⟩, ⟨1, 0, true⟩, ⟨1, 1, true⟩,
    ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨2, 2, false⟩, ⟨2, 4, false⟩, ⟨2, 6, true⟩, ⟨3, 0, true⟩,
    ⟨3, 1, false⟩, ⟨3, 3, true⟩, ⟨3, 4, false⟩, ⟨4, 1, false⟩, ⟨4, 4, true⟩, ⟨4, 5, false⟩,
    ⟨5, 0, false⟩, ⟨5, 2, true⟩, ⟨5, 3, true⟩, ⟨5, 5, false⟩, ⟨6, 0, true⟩, ⟨6, 1, true⟩,
    ⟨6, 4, true⟩, ⟨6, 5, true⟩, ⟨6, 6, true⟩, ⟨7, 2, true⟩, ⟨7, 3, true⟩, ⟨8, 0, true⟩,
    ⟨8, 1, true⟩, ⟨8, 4, true⟩, ⟨8, 5, true⟩, ⟨8, 6, true⟩, ⟨9, 2, false⟩]

theorem t3_10x7_ok : IsTiling 1 2 10 7 t3_10x7.toFinset ∧ FaultFree 1 2 10 7 t3_10x7.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `10×8` (`1×2` ブロック)。 -/
def t3_10x8 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 3, false⟩, ⟨0, 5, true⟩, ⟨0, 6, false⟩, ⟨1, 1, true⟩,
    ⟨1, 2, true⟩, ⟨1, 3, false⟩, ⟨1, 6, false⟩, ⟨2, 0, true⟩, ⟨2, 3, true⟩, ⟨2, 4, false⟩,
    ⟨2, 6, false⟩, ⟨3, 1, false⟩, ⟨3, 4, true⟩, ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨4, 0, false⟩,
    ⟨4, 2, true⟩, ⟨4, 3, true⟩, ⟨4, 6, false⟩, ⟨5, 0, true⟩, ⟨5, 1, true⟩, ⟨5, 4, false⟩,
    ⟨5, 6, false⟩, ⟨6, 2, false⟩, ⟨6, 4, true⟩, ⟨6, 5, false⟩, ⟨6, 7, true⟩, ⟨7, 0, false⟩,
    ⟨7, 2, true⟩, ⟨7, 3, true⟩, ⟨7, 5, false⟩, ⟨8, 0, true⟩, ⟨8, 1, true⟩, ⟨8, 4, true⟩,
    ⟨8, 5, true⟩, ⟨8, 6, false⟩, ⟨9, 2, false⟩, ⟨9, 6, false⟩]

theorem t3_10x8_ok : IsTiling 1 2 10 8 t3_10x8.toFinset ∧ FaultFree 1 2 10 8 t3_10x8.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `10×9` (`1×2` ブロック)。 -/
def t3_10x9 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 5, false⟩, ⟨0, 7, false⟩, ⟨1, 0, true⟩,
    ⟨1, 1, true⟩, ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, false⟩, ⟨2, 2, false⟩, ⟨2, 4, false⟩,
    ⟨2, 6, false⟩, ⟨2, 8, true⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 3, true⟩, ⟨3, 4, false⟩,
    ⟨3, 6, false⟩, ⟨4, 1, false⟩, ⟨4, 4, true⟩, ⟨4, 5, false⟩, ⟨4, 7, false⟩, ⟨5, 0, false⟩,
    ⟨5, 2, true⟩, ⟨5, 3, true⟩, ⟨5, 5, false⟩, ⟨5, 7, false⟩, ⟨6, 0, true⟩, ⟨6, 1, true⟩,
    ⟨6, 4, true⟩, ⟨6, 5, true⟩, ⟨6, 6, true⟩, ⟨6, 7, true⟩, ⟨6, 8, true⟩, ⟨7, 2, true⟩,
    ⟨7, 3, true⟩, ⟨8, 0, true⟩, ⟨8, 1, true⟩, ⟨8, 4, true⟩, ⟨8, 5, true⟩, ⟨8, 6, true⟩,
    ⟨8, 7, true⟩, ⟨8, 8, true⟩, ⟨9, 2, false⟩]

theorem t3_10x9_ok : IsTiling 1 2 10 9 t3_10x9.toFinset ∧ FaultFree 1 2 10 9 t3_10x9.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `10×10` (`1×2` ブロック)。 -/
def t3_10x10 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 3, false⟩, ⟨0, 5, true⟩, ⟨0, 6, false⟩, ⟨0, 8, false⟩,
    ⟨1, 1, true⟩, ⟨1, 2, true⟩, ⟨1, 3, false⟩, ⟨1, 6, false⟩, ⟨1, 8, false⟩, ⟨2, 0, true⟩,
    ⟨2, 3, true⟩, ⟨2, 4, false⟩, ⟨2, 6, false⟩, ⟨2, 8, false⟩, ⟨3, 1, false⟩, ⟨3, 4, true⟩,
    ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨3, 8, false⟩, ⟨4, 0, false⟩, ⟨4, 2, true⟩, ⟨4, 3, true⟩,
    ⟨4, 6, false⟩, ⟨4, 8, false⟩, ⟨5, 0, true⟩, ⟨5, 1, true⟩, ⟨5, 4, false⟩, ⟨5, 6, false⟩,
    ⟨5, 8, false⟩, ⟨6, 2, false⟩, ⟨6, 4, true⟩, ⟨6, 5, false⟩, ⟨6, 7, false⟩, ⟨6, 9, true⟩,
    ⟨7, 0, false⟩, ⟨7, 2, true⟩, ⟨7, 3, true⟩, ⟨7, 5, false⟩, ⟨7, 7, false⟩, ⟨8, 0, true⟩,
    ⟨8, 1, true⟩, ⟨8, 4, true⟩, ⟨8, 5, true⟩, ⟨8, 6, false⟩, ⟨8, 8, false⟩, ⟨9, 2, false⟩,
    ⟨9, 6, false⟩, ⟨9, 8, false⟩]

theorem t3_10x10_ok : IsTiling 1 2 10 10 t3_10x10.toFinset ∧ FaultFree 1 2 10 10 t3_10x10.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `11×6` (`1×2` ブロック)。 -/
def t3_11x6 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨1, 2, true⟩, ⟨1, 3, false⟩,
    ⟨1, 5, true⟩, ⟨2, 0, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩,
    ⟨3, 5, true⟩, ⟨4, 1, true⟩, ⟨4, 2, true⟩, ⟨4, 3, false⟩, ⟨5, 0, true⟩, ⟨5, 3, true⟩,
    ⟨5, 4, true⟩, ⟨5, 5, true⟩, ⟨6, 1, true⟩, ⟨6, 2, true⟩, ⟨7, 0, true⟩, ⟨7, 3, true⟩,
    ⟨7, 4, true⟩, ⟨7, 5, true⟩, ⟨8, 1, true⟩, ⟨8, 2, true⟩, ⟨9, 0, true⟩, ⟨9, 3, true⟩,
    ⟨9, 4, true⟩, ⟨9, 5, true⟩, ⟨10, 1, false⟩]

theorem t3_11x6_ok : IsTiling 1 2 11 6 t3_11x6.toFinset ∧ FaultFree 1 2 11 6 t3_11x6.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `11×8` (`1×2` ブロック)。 -/
def t3_11x8 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨0, 6, false⟩, ⟨1, 2, true⟩,
    ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, true⟩, ⟨2, 0, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩,
    ⟨2, 5, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨4, 1, true⟩,
    ⟨4, 2, true⟩, ⟨4, 3, false⟩, ⟨4, 6, false⟩, ⟨5, 0, true⟩, ⟨5, 3, true⟩, ⟨5, 4, true⟩,
    ⟨5, 5, true⟩, ⟨5, 6, true⟩, ⟨5, 7, true⟩, ⟨6, 1, true⟩, ⟨6, 2, true⟩, ⟨7, 0, true⟩,
    ⟨7, 3, true⟩, ⟨7, 4, true⟩, ⟨7, 5, true⟩, ⟨7, 6, true⟩, ⟨7, 7, true⟩, ⟨8, 1, true⟩,
    ⟨8, 2, true⟩, ⟨9, 0, true⟩, ⟨9, 3, true⟩, ⟨9, 4, true⟩, ⟨9, 5, true⟩, ⟨9, 6, true⟩,
    ⟨9, 7, true⟩, ⟨10, 1, false⟩]

theorem t3_11x8_ok : IsTiling 1 2 11 8 t3_11x8.toFinset ∧ FaultFree 1 2 11 8 t3_11x8.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `11×10` (`1×2` ブロック)。 -/
def t3_11x10 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨0, 6, false⟩, ⟨0, 8, false⟩,
    ⟨1, 2, true⟩, ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, false⟩, ⟨1, 9, true⟩, ⟨2, 0, false⟩,
    ⟨2, 3, true⟩, ⟨2, 4, true⟩, ⟨2, 5, false⟩, ⟨2, 7, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩,
    ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨3, 8, false⟩, ⟨4, 1, true⟩, ⟨4, 2, true⟩, ⟨4, 3, false⟩,
    ⟨4, 6, false⟩, ⟨4, 8, false⟩, ⟨5, 0, true⟩, ⟨5, 3, true⟩, ⟨5, 4, true⟩, ⟨5, 5, true⟩,
    ⟨5, 6, true⟩, ⟨5, 7, true⟩, ⟨5, 8, true⟩, ⟨5, 9, true⟩, ⟨6, 1, true⟩, ⟨6, 2, true⟩,
    ⟨7, 0, true⟩, ⟨7, 3, true⟩, ⟨7, 4, true⟩, ⟨7, 5, true⟩, ⟨7, 6, true⟩, ⟨7, 7, true⟩,
    ⟨7, 8, true⟩, ⟨7, 9, true⟩, ⟨8, 1, true⟩, ⟨8, 2, true⟩, ⟨9, 0, true⟩, ⟨9, 3, true⟩,
    ⟨9, 4, true⟩, ⟨9, 5, true⟩, ⟨9, 6, true⟩, ⟨9, 7, true⟩, ⟨9, 8, true⟩, ⟨9, 9, true⟩,
    ⟨10, 1, false⟩]

theorem t3_11x10_ok : IsTiling 1 2 11 10 t3_11x10.toFinset ∧ FaultFree 1 2 11 10 t3_11x10.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `11×12` (`1×2` ブロック)。 -/
def t3_11x12 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨0, 6, false⟩, ⟨0, 8, false⟩,
    ⟨0, 10, false⟩, ⟨1, 2, true⟩, ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, false⟩, ⟨1, 9, false⟩,
    ⟨1, 11, true⟩, ⟨2, 0, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩, ⟨2, 5, false⟩, ⟨2, 7, false⟩,
    ⟨2, 9, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨3, 8, false⟩,
    ⟨3, 10, false⟩, ⟨4, 1, true⟩, ⟨4, 2, true⟩, ⟨4, 3, false⟩, ⟨4, 6, false⟩, ⟨4, 8, false⟩,
    ⟨4, 10, false⟩, ⟨5, 0, true⟩, ⟨5, 3, true⟩, ⟨5, 4, true⟩, ⟨5, 5, true⟩, ⟨5, 6, true⟩,
    ⟨5, 7, true⟩, ⟨5, 8, true⟩, ⟨5, 9, true⟩, ⟨5, 10, true⟩, ⟨5, 11, true⟩, ⟨6, 1, true⟩,
    ⟨6, 2, true⟩, ⟨7, 0, true⟩, ⟨7, 3, true⟩, ⟨7, 4, true⟩, ⟨7, 5, true⟩, ⟨7, 6, true⟩,
    ⟨7, 7, true⟩, ⟨7, 8, true⟩, ⟨7, 9, true⟩, ⟨7, 10, true⟩, ⟨7, 11, true⟩, ⟨8, 1, true⟩,
    ⟨8, 2, true⟩, ⟨9, 0, true⟩, ⟨9, 3, true⟩, ⟨9, 4, true⟩, ⟨9, 5, true⟩, ⟨9, 6, true⟩,
    ⟨9, 7, true⟩, ⟨9, 8, true⟩, ⟨9, 9, true⟩, ⟨9, 10, true⟩, ⟨9, 11, true⟩, ⟨10, 1, false⟩]

theorem t3_11x12_ok : IsTiling 1 2 11 12 t3_11x12.toFinset ∧ FaultFree 1 2 11 12 t3_11x12.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三の `11×14` (`1×2` ブロック)。 -/
def t3_11x14 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨0, 6, false⟩, ⟨0, 8, false⟩,
    ⟨0, 10, false⟩, ⟨0, 12, false⟩, ⟨1, 2, true⟩, ⟨1, 3, false⟩, ⟨1, 5, false⟩, ⟨1, 7, false⟩,
    ⟨1, 9, false⟩, ⟨1, 11, false⟩, ⟨1, 13, true⟩, ⟨2, 0, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩,
    ⟨2, 5, false⟩, ⟨2, 7, false⟩, ⟨2, 9, false⟩, ⟨2, 11, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩,
    ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨3, 8, false⟩, ⟨3, 10, false⟩, ⟨3, 12, false⟩, ⟨4, 1, true⟩,
    ⟨4, 2, true⟩, ⟨4, 3, false⟩, ⟨4, 6, false⟩, ⟨4, 8, false⟩, ⟨4, 10, false⟩, ⟨4, 12, false⟩,
    ⟨5, 0, true⟩, ⟨5, 3, true⟩, ⟨5, 4, true⟩, ⟨5, 5, true⟩, ⟨5, 6, true⟩, ⟨5, 7, true⟩,
    ⟨5, 8, true⟩, ⟨5, 9, true⟩, ⟨5, 10, true⟩, ⟨5, 11, true⟩, ⟨5, 12, true⟩, ⟨5, 13, true⟩,
    ⟨6, 1, true⟩, ⟨6, 2, true⟩, ⟨7, 0, true⟩, ⟨7, 3, true⟩, ⟨7, 4, true⟩, ⟨7, 5, true⟩,
    ⟨7, 6, true⟩, ⟨7, 7, true⟩, ⟨7, 8, true⟩, ⟨7, 9, true⟩, ⟨7, 10, true⟩, ⟨7, 11, true⟩,
    ⟨7, 12, true⟩, ⟨7, 13, true⟩, ⟨8, 1, true⟩, ⟨8, 2, true⟩, ⟨9, 0, true⟩, ⟨9, 3, true⟩,
    ⟨9, 4, true⟩, ⟨9, 5, true⟩, ⟨9, 6, true⟩, ⟨9, 7, true⟩, ⟨9, 8, true⟩, ⟨9, 9, true⟩,
    ⟨9, 10, true⟩, ⟨9, 11, true⟩, ⟨9, 12, true⟩, ⟨9, 13, true⟩, ⟨10, 1, false⟩]

theorem t3_11x14_ok : IsTiling 1 2 11 14 t3_11x14.toFinset ∧ FaultFree 1 2 11 14 t3_11x14.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表三に描かれた敷き詰めの一覧 (縦, 横, 配置)。全部で 38 個。 -/
def table3 : List (ℕ × ℕ × List Brick) :=
  [(5, 6, t3_5x6), (5, 8, t3_5x8), (5, 10, t3_5x10), (5, 12, t3_5x12), (5, 14, t3_5x14),
    (6, 5, t3_6x5), (6, 7, t3_6x7), (6, 8, t3_6x8), (6, 9, t3_6x9), (6, 10, t3_6x10),
    (6, 11, t3_6x11), (7, 6, t3_7x6), (7, 8, t3_7x8), (7, 10, t3_7x10), (7, 12, t3_7x12),
    (7, 14, t3_7x14), (8, 5, t3_8x5), (8, 6, t3_8x6), (8, 7, t3_8x7), (8, 8, t3_8x8),
    (8, 9, t3_8x9), (8, 10, t3_8x10), (9, 6, t3_9x6), (9, 8, t3_9x8), (9, 10, t3_9x10),
    (9, 12, t3_9x12), (9, 14, t3_9x14), (10, 5, t3_10x5), (10, 6, t3_10x6), (10, 7, t3_10x7),
    (10, 8, t3_10x8), (10, 9, t3_10x9), (10, 10, t3_10x10), (11, 6, t3_11x6), (11, 8, t3_11x8),
    (11, 10, t3_11x10), (11, 12, t3_11x12), (11, 14, t3_11x14)]

/-- 表三の敷き詰めは、どれも `1×2` ブロックによる貫通線のない長方形である。 -/
theorem table3_ok : ∀ e ∈ table3, IsTiling 1 2 e.1 e.2.1 e.2.2.toFinset ∧ FaultFree 1 2 e.1 e.2.1 e.2.2.toFinset := by
  have h : (table3.all fun e => checkTiling 1 2 e.1 e.2.1 e.2.2 && checkFF 1 2 e.1 e.2.1 e.2.2) = true := by
    decide +kernel
  intro e he
  have h' := List.all_eq_true.mp h e he
  rw [Bool.and_eq_true] at h'
  exact check_sound (by decide) (by decide) h'.1 h'.2

theorem table3_length : table3.length = 38 := by decide

/-- 表三に載っている大きさ。 -/
theorem table3_sizes : table3.map (fun e => (e.1, e.2.1)) =
  [(5, 6), (5, 8), (5, 10), (5, 12), (5, 14), (6, 5), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11),
    (7, 6), (7, 8), (7, 10), (7, 12), (7, 14), (8, 5), (8, 6), (8, 7), (8, 8), (8, 9), (8, 10),
    (9, 6), (9, 8), (9, 10), (9, 12), (9, 14), (10, 5), (10, 6), (10, 7), (10, 8), (10, 9),
    (10, 10), (11, 6), (11, 8), (11, 10), (11, 12), (11, 14)] := by
  decide +kernel

/-- 表四の `7×9` (`1×3` ブロック)。 -/
def t4_7x9 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨1, 3, true⟩,
    ⟨1, 4, false⟩, ⟨1, 7, true⟩, ⟨1, 8, true⟩, ⟨2, 4, true⟩, ⟨2, 5, true⟩, ⟨2, 6, true⟩,
    ⟨3, 0, false⟩, ⟨4, 0, true⟩, ⟨4, 1, false⟩, ⟨4, 7, true⟩, ⟨4, 8, true⟩, ⟨5, 1, false⟩,
    ⟨5, 4, false⟩, ⟨6, 1, false⟩, ⟨6, 4, false⟩]

theorem t4_7x9_ok : IsTiling 1 3 7 9 t4_7x9.toFinset ∧ FaultFree 1 3 7 9 t4_7x9.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `7×12` (`1×3` ブロック)。 -/
def t4_7x12 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩,
    ⟨1, 3, true⟩, ⟨1, 4, false⟩, ⟨1, 7, false⟩, ⟨1, 10, true⟩, ⟨1, 11, true⟩, ⟨2, 4, true⟩,
    ⟨2, 5, true⟩, ⟨2, 6, true⟩, ⟨2, 7, true⟩, ⟨2, 8, true⟩, ⟨2, 9, true⟩, ⟨3, 0, false⟩,
    ⟨4, 0, true⟩, ⟨4, 1, false⟩, ⟨4, 10, true⟩, ⟨4, 11, true⟩, ⟨5, 1, false⟩, ⟨5, 4, false⟩,
    ⟨5, 7, false⟩, ⟨6, 1, false⟩, ⟨6, 4, false⟩, ⟨6, 7, false⟩]

theorem t4_7x12_ok : IsTiling 1 3 7 12 t4_7x12.toFinset ∧ FaultFree 1 3 7 12 t4_7x12.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `7×15` (`1×3` ブロック)。 -/
def t4_7x15 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩,
    ⟨0, 12, false⟩, ⟨1, 3, true⟩, ⟨1, 4, false⟩, ⟨1, 7, false⟩, ⟨1, 10, false⟩, ⟨1, 13, true⟩,
    ⟨1, 14, true⟩, ⟨2, 4, true⟩, ⟨2, 5, true⟩, ⟨2, 6, true⟩, ⟨2, 7, true⟩, ⟨2, 8, true⟩,
    ⟨2, 9, true⟩, ⟨2, 10, true⟩, ⟨2, 11, true⟩, ⟨2, 12, true⟩, ⟨3, 0, false⟩, ⟨4, 0, true⟩,
    ⟨4, 1, false⟩, ⟨4, 13, true⟩, ⟨4, 14, true⟩, ⟨5, 1, false⟩, ⟨5, 4, false⟩, ⟨5, 7, false⟩,
    ⟨5, 10, false⟩, ⟨6, 1, false⟩, ⟨6, 4, false⟩, ⟨6, 7, false⟩, ⟨6, 10, false⟩]

theorem t4_7x15_ok : IsTiling 1 3 7 15 t4_7x15.toFinset ∧ FaultFree 1 3 7 15 t4_7x15.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `7×18` (`1×3` ブロック)。 -/
def t4_7x18 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩,
    ⟨0, 12, false⟩, ⟨0, 15, false⟩, ⟨1, 3, true⟩, ⟨1, 4, false⟩, ⟨1, 7, false⟩, ⟨1, 10, false⟩,
    ⟨1, 13, false⟩, ⟨1, 16, true⟩, ⟨1, 17, true⟩, ⟨2, 4, true⟩, ⟨2, 5, true⟩, ⟨2, 6, true⟩,
    ⟨2, 7, true⟩, ⟨2, 8, true⟩, ⟨2, 9, true⟩, ⟨2, 10, true⟩, ⟨2, 11, true⟩, ⟨2, 12, true⟩,
    ⟨2, 13, true⟩, ⟨2, 14, true⟩, ⟨2, 15, true⟩, ⟨3, 0, false⟩, ⟨4, 0, true⟩, ⟨4, 1, false⟩,
    ⟨4, 16, true⟩, ⟨4, 17, true⟩, ⟨5, 1, false⟩, ⟨5, 4, false⟩, ⟨5, 7, false⟩, ⟨5, 10, false⟩,
    ⟨5, 13, false⟩, ⟨6, 1, false⟩, ⟨6, 4, false⟩, ⟨6, 7, false⟩, ⟨6, 10, false⟩, ⟨6, 13, false⟩]

theorem t4_7x18_ok : IsTiling 1 3 7 18 t4_7x18.toFinset ∧ FaultFree 1 3 7 18 t4_7x18.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `8×9` (`1×3` ブロック)。 -/
def t4_8x9 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨1, 3, false⟩,
    ⟨1, 6, false⟩, ⟨2, 3, true⟩, ⟨2, 4, false⟩, ⟨2, 7, true⟩, ⟨2, 8, true⟩, ⟨3, 0, false⟩,
    ⟨3, 4, true⟩, ⟨3, 5, true⟩, ⟨3, 6, true⟩, ⟨4, 0, false⟩, ⟨5, 0, true⟩, ⟨5, 1, false⟩,
    ⟨5, 7, true⟩, ⟨5, 8, true⟩, ⟨6, 1, false⟩, ⟨6, 4, false⟩, ⟨7, 1, false⟩, ⟨7, 4, false⟩]

theorem t4_8x9_ok : IsTiling 1 3 8 9 t4_8x9.toFinset ∧ FaultFree 1 3 8 9 t4_8x9.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `8×12` (`1×3` ブロック)。 -/
def t4_8x12 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩,
    ⟨1, 3, false⟩, ⟨1, 6, false⟩, ⟨1, 9, false⟩, ⟨2, 3, true⟩, ⟨2, 4, false⟩, ⟨2, 7, false⟩,
    ⟨2, 10, true⟩, ⟨2, 11, true⟩, ⟨3, 0, false⟩, ⟨3, 4, true⟩, ⟨3, 5, true⟩, ⟨3, 6, true⟩,
    ⟨3, 7, true⟩, ⟨3, 8, true⟩, ⟨3, 9, true⟩, ⟨4, 0, false⟩, ⟨5, 0, true⟩, ⟨5, 1, false⟩,
    ⟨5, 10, true⟩, ⟨5, 11, true⟩, ⟨6, 1, false⟩, ⟨6, 4, false⟩, ⟨6, 7, false⟩, ⟨7, 1, false⟩,
    ⟨7, 4, false⟩, ⟨7, 7, false⟩]

theorem t4_8x12_ok : IsTiling 1 3 8 12 t4_8x12.toFinset ∧ FaultFree 1 3 8 12 t4_8x12.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `8×15` (`1×3` ブロック)。 -/
def t4_8x15 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩,
    ⟨0, 12, false⟩, ⟨1, 3, false⟩, ⟨1, 6, false⟩, ⟨1, 9, false⟩, ⟨1, 12, false⟩, ⟨2, 3, true⟩,
    ⟨2, 4, false⟩, ⟨2, 7, false⟩, ⟨2, 10, false⟩, ⟨2, 13, true⟩, ⟨2, 14, true⟩, ⟨3, 0, false⟩,
    ⟨3, 4, true⟩, ⟨3, 5, true⟩, ⟨3, 6, true⟩, ⟨3, 7, true⟩, ⟨3, 8, true⟩, ⟨3, 9, true⟩,
    ⟨3, 10, true⟩, ⟨3, 11, true⟩, ⟨3, 12, true⟩, ⟨4, 0, false⟩, ⟨5, 0, true⟩, ⟨5, 1, false⟩,
    ⟨5, 13, true⟩, ⟨5, 14, true⟩, ⟨6, 1, false⟩, ⟨6, 4, false⟩, ⟨6, 7, false⟩, ⟨6, 10, false⟩,
    ⟨7, 1, false⟩, ⟨7, 4, false⟩, ⟨7, 7, false⟩, ⟨7, 10, false⟩]

theorem t4_8x15_ok : IsTiling 1 3 8 15 t4_8x15.toFinset ∧ FaultFree 1 3 8 15 t4_8x15.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `8×18` (`1×3` ブロック)。 -/
def t4_8x18 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩,
    ⟨0, 12, false⟩, ⟨0, 15, false⟩, ⟨1, 3, false⟩, ⟨1, 6, false⟩, ⟨1, 9, false⟩, ⟨1, 12, false⟩,
    ⟨1, 15, false⟩, ⟨2, 3, true⟩, ⟨2, 4, false⟩, ⟨2, 7, false⟩, ⟨2, 10, false⟩, ⟨2, 13, false⟩,
    ⟨2, 16, true⟩, ⟨2, 17, true⟩, ⟨3, 0, false⟩, ⟨3, 4, true⟩, ⟨3, 5, true⟩, ⟨3, 6, true⟩,
    ⟨3, 7, true⟩, ⟨3, 8, true⟩, ⟨3, 9, true⟩, ⟨3, 10, true⟩, ⟨3, 11, true⟩, ⟨3, 12, true⟩,
    ⟨3, 13, true⟩, ⟨3, 14, true⟩, ⟨3, 15, true⟩, ⟨4, 0, false⟩, ⟨5, 0, true⟩, ⟨5, 1, false⟩,
    ⟨5, 16, true⟩, ⟨5, 17, true⟩, ⟨6, 1, false⟩, ⟨6, 4, false⟩, ⟨6, 7, false⟩, ⟨6, 10, false⟩,
    ⟨6, 13, false⟩, ⟨7, 1, false⟩, ⟨7, 4, false⟩, ⟨7, 7, false⟩, ⟨7, 10, false⟩, ⟨7, 13, false⟩]

theorem t4_8x18_ok : IsTiling 1 3 8 18 t4_8x18.toFinset ∧ FaultFree 1 3 8 18 t4_8x18.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `9×7` (`1×3` ブロック)。 -/
def t4_9x7 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨1, 0, true⟩, ⟨1, 1, true⟩, ⟨1, 2, true⟩,
    ⟨1, 4, false⟩, ⟨2, 4, false⟩, ⟨3, 3, false⟩, ⟨3, 6, true⟩, ⟨4, 0, true⟩, ⟨4, 1, true⟩,
    ⟨4, 2, false⟩, ⟨4, 5, true⟩, ⟨5, 2, false⟩, ⟨6, 2, false⟩, ⟨6, 6, true⟩, ⟨7, 0, false⟩,
    ⟨7, 3, false⟩, ⟨8, 0, false⟩, ⟨8, 3, false⟩]

theorem t4_9x7_ok : IsTiling 1 3 9 7 t4_9x7.toFinset ∧ FaultFree 1 3 9 7 t4_9x7.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `9×8` (`1×3` ブロック)。 -/
def t4_9x8 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 3, true⟩, ⟨0, 4, true⟩, ⟨0, 5, false⟩, ⟨1, 0, true⟩, ⟨1, 1, true⟩,
    ⟨1, 2, true⟩, ⟨1, 5, false⟩, ⟨2, 5, false⟩, ⟨3, 3, false⟩, ⟨3, 6, true⟩, ⟨3, 7, true⟩,
    ⟨4, 0, true⟩, ⟨4, 1, true⟩, ⟨4, 2, false⟩, ⟨4, 5, true⟩, ⟨5, 2, false⟩, ⟨6, 2, false⟩,
    ⟨6, 6, true⟩, ⟨6, 7, true⟩, ⟨7, 0, false⟩, ⟨7, 3, false⟩, ⟨8, 0, false⟩, ⟨8, 3, false⟩]

theorem t4_9x8_ok : IsTiling 1 3 9 8 t4_9x8.toFinset ∧ FaultFree 1 3 9 8 t4_9x8.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `9×9` (`1×3` ブロック)。 -/
def t4_9x9 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 7, true⟩, ⟨0, 8, true⟩, ⟨1, 0, false⟩,
    ⟨1, 4, false⟩, ⟨2, 0, true⟩, ⟨2, 1, true⟩, ⟨2, 2, true⟩, ⟨2, 4, false⟩, ⟨3, 3, true⟩,
    ⟨3, 4, true⟩, ⟨3, 5, true⟩, ⟨3, 6, false⟩, ⟨4, 6, true⟩, ⟨4, 7, true⟩, ⟨4, 8, true⟩,
    ⟨5, 0, false⟩, ⟨6, 0, true⟩, ⟨6, 1, true⟩, ⟨6, 2, false⟩, ⟨6, 5, true⟩, ⟨7, 2, false⟩,
    ⟨7, 6, false⟩, ⟨8, 2, false⟩, ⟨8, 6, false⟩]

theorem t4_9x9_ok : IsTiling 1 3 9 9 t4_9x9.toFinset ∧ FaultFree 1 3 9 9 t4_9x9.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `9×10` (`1×3` ブロック)。 -/
def t4_9x10 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 7, false⟩, ⟨1, 0, true⟩, ⟨1, 1, true⟩,
    ⟨1, 2, true⟩, ⟨1, 4, false⟩, ⟨1, 7, false⟩, ⟨2, 4, false⟩, ⟨2, 7, false⟩, ⟨3, 3, false⟩,
    ⟨3, 6, false⟩, ⟨3, 9, true⟩, ⟨4, 0, true⟩, ⟨4, 1, true⟩, ⟨4, 2, false⟩, ⟨4, 5, true⟩,
    ⟨4, 6, false⟩, ⟨5, 2, false⟩, ⟨5, 6, false⟩, ⟨6, 2, false⟩, ⟨6, 6, true⟩, ⟨6, 7, true⟩,
    ⟨6, 8, true⟩, ⟨6, 9, true⟩, ⟨7, 0, false⟩, ⟨7, 3, false⟩, ⟨8, 0, false⟩, ⟨8, 3, false⟩]

theorem t4_9x10_ok : IsTiling 1 3 9 10 t4_9x10.toFinset ∧ FaultFree 1 3 9 10 t4_9x10.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `9×11` (`1×3` ブロック)。 -/
def t4_9x11 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 7, true⟩, ⟨0, 8, false⟩, ⟨1, 0, true⟩,
    ⟨1, 1, true⟩, ⟨1, 2, true⟩, ⟨1, 4, false⟩, ⟨1, 8, false⟩, ⟨2, 4, false⟩, ⟨2, 8, false⟩,
    ⟨3, 3, false⟩, ⟨3, 6, false⟩, ⟨3, 9, true⟩, ⟨3, 10, true⟩, ⟨4, 0, true⟩, ⟨4, 1, true⟩,
    ⟨4, 2, false⟩, ⟨4, 5, true⟩, ⟨4, 6, false⟩, ⟨5, 2, false⟩, ⟨5, 6, false⟩, ⟨6, 2, false⟩,
    ⟨6, 6, true⟩, ⟨6, 7, true⟩, ⟨6, 8, true⟩, ⟨6, 9, true⟩, ⟨6, 10, true⟩, ⟨7, 0, false⟩,
    ⟨7, 3, false⟩, ⟨8, 0, false⟩, ⟨8, 3, false⟩]

theorem t4_9x11_ok : IsTiling 1 3 9 11 t4_9x11.toFinset ∧ FaultFree 1 3 9 11 t4_9x11.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `10×9` (`1×3` ブロック)。 -/
def t4_10x9 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨1, 3, true⟩,
    ⟨1, 4, true⟩, ⟨1, 5, true⟩, ⟨1, 6, false⟩, ⟨2, 6, false⟩, ⟨3, 0, true⟩, ⟨3, 1, true⟩,
    ⟨3, 2, true⟩, ⟨3, 6, false⟩, ⟨4, 3, true⟩, ⟨4, 4, false⟩, ⟨4, 7, true⟩, ⟨4, 8, true⟩,
    ⟨5, 4, true⟩, ⟨5, 5, true⟩, ⟨5, 6, true⟩, ⟨6, 0, false⟩, ⟨7, 0, true⟩, ⟨7, 1, false⟩,
    ⟨7, 7, true⟩, ⟨7, 8, true⟩, ⟨8, 1, false⟩, ⟨8, 4, false⟩, ⟨9, 1, false⟩, ⟨9, 4, false⟩]

theorem t4_10x9_ok : IsTiling 1 3 10 9 t4_10x9.toFinset ∧ FaultFree 1 3 10 9 t4_10x9.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `10×12` (`1×3` ブロック)。 -/
def t4_10x12 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩,
    ⟨1, 3, true⟩, ⟨1, 4, true⟩, ⟨1, 5, true⟩, ⟨1, 6, true⟩, ⟨1, 7, true⟩, ⟨1, 8, true⟩,
    ⟨1, 9, false⟩, ⟨2, 9, false⟩, ⟨3, 0, true⟩, ⟨3, 1, true⟩, ⟨3, 2, true⟩, ⟨3, 9, false⟩,
    ⟨4, 3, true⟩, ⟨4, 4, false⟩, ⟨4, 7, false⟩, ⟨4, 10, true⟩, ⟨4, 11, true⟩, ⟨5, 4, true⟩,
    ⟨5, 5, true⟩, ⟨5, 6, true⟩, ⟨5, 7, true⟩, ⟨5, 8, true⟩, ⟨5, 9, true⟩, ⟨6, 0, false⟩,
    ⟨7, 0, true⟩, ⟨7, 1, false⟩, ⟨7, 10, true⟩, ⟨7, 11, true⟩, ⟨8, 1, false⟩, ⟨8, 4, false⟩,
    ⟨8, 7, false⟩, ⟨9, 1, false⟩, ⟨9, 4, false⟩, ⟨9, 7, false⟩]

theorem t4_10x12_ok : IsTiling 1 3 10 12 t4_10x12.toFinset ∧ FaultFree 1 3 10 12 t4_10x12.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `10×15` (`1×3` ブロック)。 -/
def t4_10x15 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩,
    ⟨0, 12, false⟩, ⟨1, 3, true⟩, ⟨1, 4, true⟩, ⟨1, 5, true⟩, ⟨1, 6, true⟩, ⟨1, 7, true⟩,
    ⟨1, 8, true⟩, ⟨1, 9, true⟩, ⟨1, 10, true⟩, ⟨1, 11, true⟩, ⟨1, 12, false⟩, ⟨2, 12, false⟩,
    ⟨3, 0, true⟩, ⟨3, 1, true⟩, ⟨3, 2, true⟩, ⟨3, 12, false⟩, ⟨4, 3, true⟩, ⟨4, 4, false⟩,
    ⟨4, 7, false⟩, ⟨4, 10, false⟩, ⟨4, 13, true⟩, ⟨4, 14, true⟩, ⟨5, 4, true⟩, ⟨5, 5, true⟩,
    ⟨5, 6, true⟩, ⟨5, 7, true⟩, ⟨5, 8, true⟩, ⟨5, 9, true⟩, ⟨5, 10, true⟩, ⟨5, 11, true⟩,
    ⟨5, 12, true⟩, ⟨6, 0, false⟩, ⟨7, 0, true⟩, ⟨7, 1, false⟩, ⟨7, 13, true⟩, ⟨7, 14, true⟩,
    ⟨8, 1, false⟩, ⟨8, 4, false⟩, ⟨8, 7, false⟩, ⟨8, 10, false⟩, ⟨9, 1, false⟩, ⟨9, 4, false⟩,
    ⟨9, 7, false⟩, ⟨9, 10, false⟩]

theorem t4_10x15_ok : IsTiling 1 3 10 15 t4_10x15.toFinset ∧ FaultFree 1 3 10 15 t4_10x15.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `10×18` (`1×3` ブロック)。 -/
def t4_10x18 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩,
    ⟨0, 12, false⟩, ⟨0, 15, false⟩, ⟨1, 3, true⟩, ⟨1, 4, true⟩, ⟨1, 5, true⟩, ⟨1, 6, true⟩,
    ⟨1, 7, true⟩, ⟨1, 8, true⟩, ⟨1, 9, true⟩, ⟨1, 10, true⟩, ⟨1, 11, true⟩, ⟨1, 12, true⟩,
    ⟨1, 13, true⟩, ⟨1, 14, true⟩, ⟨1, 15, false⟩, ⟨2, 15, false⟩, ⟨3, 0, true⟩, ⟨3, 1, true⟩,
    ⟨3, 2, true⟩, ⟨3, 15, false⟩, ⟨4, 3, true⟩, ⟨4, 4, false⟩, ⟨4, 7, false⟩, ⟨4, 10, false⟩,
    ⟨4, 13, false⟩, ⟨4, 16, true⟩, ⟨4, 17, true⟩, ⟨5, 4, true⟩, ⟨5, 5, true⟩, ⟨5, 6, true⟩,
    ⟨5, 7, true⟩, ⟨5, 8, true⟩, ⟨5, 9, true⟩, ⟨5, 10, true⟩, ⟨5, 11, true⟩, ⟨5, 12, true⟩,
    ⟨5, 13, true⟩, ⟨5, 14, true⟩, ⟨5, 15, true⟩, ⟨6, 0, false⟩, ⟨7, 0, true⟩, ⟨7, 1, false⟩,
    ⟨7, 16, true⟩, ⟨7, 17, true⟩, ⟨8, 1, false⟩, ⟨8, 4, false⟩, ⟨8, 7, false⟩, ⟨8, 10, false⟩,
    ⟨8, 13, false⟩, ⟨9, 1, false⟩, ⟨9, 4, false⟩, ⟨9, 7, false⟩, ⟨9, 10, false⟩, ⟨9, 13, false⟩]

theorem t4_10x18_ok : IsTiling 1 3 10 18 t4_10x18.toFinset ∧ FaultFree 1 3 10 18 t4_10x18.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `11×9` (`1×3` ブロック)。 -/
def t4_11x9 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨1, 3, false⟩,
    ⟨1, 6, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩, ⟨2, 5, true⟩, ⟨2, 6, false⟩, ⟨3, 0, false⟩,
    ⟨3, 6, false⟩, ⟨4, 0, true⟩, ⟨4, 1, true⟩, ⟨4, 2, true⟩, ⟨4, 6, false⟩, ⟨5, 3, true⟩,
    ⟨5, 4, false⟩, ⟨5, 7, true⟩, ⟨5, 8, true⟩, ⟨6, 4, true⟩, ⟨6, 5, true⟩, ⟨6, 6, true⟩,
    ⟨7, 0, false⟩, ⟨8, 0, true⟩, ⟨8, 1, false⟩, ⟨8, 7, true⟩, ⟨8, 8, true⟩, ⟨9, 1, false⟩,
    ⟨9, 4, false⟩, ⟨10, 1, false⟩, ⟨10, 4, false⟩]

theorem t4_11x9_ok : IsTiling 1 3 11 9 t4_11x9.toFinset ∧ FaultFree 1 3 11 9 t4_11x9.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `11×12` (`1×3` ブロック)。 -/
def t4_11x12 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩,
    ⟨1, 3, false⟩, ⟨1, 6, false⟩, ⟨1, 9, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩, ⟨2, 5, true⟩,
    ⟨2, 6, true⟩, ⟨2, 7, true⟩, ⟨2, 8, true⟩, ⟨2, 9, false⟩, ⟨3, 0, false⟩, ⟨3, 9, false⟩,
    ⟨4, 0, true⟩, ⟨4, 1, true⟩, ⟨4, 2, true⟩, ⟨4, 9, false⟩, ⟨5, 3, true⟩, ⟨5, 4, false⟩,
    ⟨5, 7, false⟩, ⟨5, 10, true⟩, ⟨5, 11, true⟩, ⟨6, 4, true⟩, ⟨6, 5, true⟩, ⟨6, 6, true⟩,
    ⟨6, 7, true⟩, ⟨6, 8, true⟩, ⟨6, 9, true⟩, ⟨7, 0, false⟩, ⟨8, 0, true⟩, ⟨8, 1, false⟩,
    ⟨8, 10, true⟩, ⟨8, 11, true⟩, ⟨9, 1, false⟩, ⟨9, 4, false⟩, ⟨9, 7, false⟩, ⟨10, 1, false⟩,
    ⟨10, 4, false⟩, ⟨10, 7, false⟩]

theorem t4_11x12_ok : IsTiling 1 3 11 12 t4_11x12.toFinset ∧ FaultFree 1 3 11 12 t4_11x12.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `11×15` (`1×3` ブロック)。 -/
def t4_11x15 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩,
    ⟨0, 12, false⟩, ⟨1, 3, false⟩, ⟨1, 6, false⟩, ⟨1, 9, false⟩, ⟨1, 12, false⟩, ⟨2, 3, true⟩,
    ⟨2, 4, true⟩, ⟨2, 5, true⟩, ⟨2, 6, true⟩, ⟨2, 7, true⟩, ⟨2, 8, true⟩, ⟨2, 9, true⟩,
    ⟨2, 10, true⟩, ⟨2, 11, true⟩, ⟨2, 12, false⟩, ⟨3, 0, false⟩, ⟨3, 12, false⟩, ⟨4, 0, true⟩,
    ⟨4, 1, true⟩, ⟨4, 2, true⟩, ⟨4, 12, false⟩, ⟨5, 3, true⟩, ⟨5, 4, false⟩, ⟨5, 7, false⟩,
    ⟨5, 10, false⟩, ⟨5, 13, true⟩, ⟨5, 14, true⟩, ⟨6, 4, true⟩, ⟨6, 5, true⟩, ⟨6, 6, true⟩,
    ⟨6, 7, true⟩, ⟨6, 8, true⟩, ⟨6, 9, true⟩, ⟨6, 10, true⟩, ⟨6, 11, true⟩, ⟨6, 12, true⟩,
    ⟨7, 0, false⟩, ⟨8, 0, true⟩, ⟨8, 1, false⟩, ⟨8, 13, true⟩, ⟨8, 14, true⟩, ⟨9, 1, false⟩,
    ⟨9, 4, false⟩, ⟨9, 7, false⟩, ⟨9, 10, false⟩, ⟨10, 1, false⟩, ⟨10, 4, false⟩, ⟨10, 7, false⟩,
    ⟨10, 10, false⟩]

theorem t4_11x15_ok : IsTiling 1 3 11 15 t4_11x15.toFinset ∧ FaultFree 1 3 11 15 t4_11x15.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `11×18` (`1×3` ブロック)。 -/
def t4_11x18 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩,
    ⟨0, 12, false⟩, ⟨0, 15, false⟩, ⟨1, 3, false⟩, ⟨1, 6, false⟩, ⟨1, 9, false⟩, ⟨1, 12, false⟩,
    ⟨1, 15, false⟩, ⟨2, 3, true⟩, ⟨2, 4, true⟩, ⟨2, 5, true⟩, ⟨2, 6, true⟩, ⟨2, 7, true⟩,
    ⟨2, 8, true⟩, ⟨2, 9, true⟩, ⟨2, 10, true⟩, ⟨2, 11, true⟩, ⟨2, 12, true⟩, ⟨2, 13, true⟩,
    ⟨2, 14, true⟩, ⟨2, 15, false⟩, ⟨3, 0, false⟩, ⟨3, 15, false⟩, ⟨4, 0, true⟩, ⟨4, 1, true⟩,
    ⟨4, 2, true⟩, ⟨4, 15, false⟩, ⟨5, 3, true⟩, ⟨5, 4, false⟩, ⟨5, 7, false⟩, ⟨5, 10, false⟩,
    ⟨5, 13, false⟩, ⟨5, 16, true⟩, ⟨5, 17, true⟩, ⟨6, 4, true⟩, ⟨6, 5, true⟩, ⟨6, 6, true⟩,
    ⟨6, 7, true⟩, ⟨6, 8, true⟩, ⟨6, 9, true⟩, ⟨6, 10, true⟩, ⟨6, 11, true⟩, ⟨6, 12, true⟩,
    ⟨6, 13, true⟩, ⟨6, 14, true⟩, ⟨6, 15, true⟩, ⟨7, 0, false⟩, ⟨8, 0, true⟩, ⟨8, 1, false⟩,
    ⟨8, 16, true⟩, ⟨8, 17, true⟩, ⟨9, 1, false⟩, ⟨9, 4, false⟩, ⟨9, 7, false⟩, ⟨9, 10, false⟩,
    ⟨9, 13, false⟩, ⟨10, 1, false⟩, ⟨10, 4, false⟩, ⟨10, 7, false⟩, ⟨10, 10, false⟩,
    ⟨10, 13, false⟩]

theorem t4_11x18_ok : IsTiling 1 3 11 18 t4_11x18.toFinset ∧ FaultFree 1 3 11 18 t4_11x18.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `12×7` (`1×3` ブロック)。 -/
def t4_12x7 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨1, 0, true⟩, ⟨1, 1, true⟩, ⟨1, 2, true⟩,
    ⟨1, 4, false⟩, ⟨2, 4, false⟩, ⟨3, 3, false⟩, ⟨3, 6, true⟩, ⟨4, 0, true⟩, ⟨4, 1, true⟩,
    ⟨4, 2, false⟩, ⟨4, 5, true⟩, ⟨5, 2, false⟩, ⟨6, 2, false⟩, ⟨6, 6, true⟩, ⟨7, 0, true⟩,
    ⟨7, 1, true⟩, ⟨7, 2, false⟩, ⟨7, 5, true⟩, ⟨8, 2, false⟩, ⟨9, 2, false⟩, ⟨9, 6, true⟩,
    ⟨10, 0, false⟩, ⟨10, 3, false⟩, ⟨11, 0, false⟩, ⟨11, 3, false⟩]

theorem t4_12x7_ok : IsTiling 1 3 12 7 t4_12x7.toFinset ∧ FaultFree 1 3 12 7 t4_12x7.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `12×8` (`1×3` ブロック)。 -/
def t4_12x8 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 3, true⟩, ⟨0, 4, true⟩, ⟨0, 5, false⟩, ⟨1, 0, true⟩, ⟨1, 1, true⟩,
    ⟨1, 2, true⟩, ⟨1, 5, false⟩, ⟨2, 5, false⟩, ⟨3, 3, false⟩, ⟨3, 6, true⟩, ⟨3, 7, true⟩,
    ⟨4, 0, true⟩, ⟨4, 1, true⟩, ⟨4, 2, false⟩, ⟨4, 5, true⟩, ⟨5, 2, false⟩, ⟨6, 2, false⟩,
    ⟨6, 6, true⟩, ⟨6, 7, true⟩, ⟨7, 0, true⟩, ⟨7, 1, true⟩, ⟨7, 2, false⟩, ⟨7, 5, true⟩,
    ⟨8, 2, false⟩, ⟨9, 2, false⟩, ⟨9, 6, true⟩, ⟨9, 7, true⟩, ⟨10, 0, false⟩, ⟨10, 3, false⟩,
    ⟨11, 0, false⟩, ⟨11, 3, false⟩]

theorem t4_12x8_ok : IsTiling 1 3 12 8 t4_12x8.toFinset ∧ FaultFree 1 3 12 8 t4_12x8.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `12×9` (`1×3` ブロック)。 -/
def t4_12x9 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 3, true⟩, ⟨0, 4, true⟩, ⟨0, 5, false⟩, ⟨0, 8, true⟩, ⟨1, 0, true⟩,
    ⟨1, 1, true⟩, ⟨1, 2, true⟩, ⟨1, 5, false⟩, ⟨2, 5, false⟩, ⟨3, 3, false⟩, ⟨3, 6, true⟩,
    ⟨3, 7, true⟩, ⟨3, 8, true⟩, ⟨4, 0, true⟩, ⟨4, 1, true⟩, ⟨4, 2, false⟩, ⟨4, 5, true⟩,
    ⟨5, 2, false⟩, ⟨6, 2, true⟩, ⟨6, 3, true⟩, ⟨6, 4, true⟩, ⟨6, 6, false⟩, ⟨7, 0, true⟩,
    ⟨7, 1, true⟩, ⟨7, 5, true⟩, ⟨7, 6, false⟩, ⟨8, 6, false⟩, ⟨9, 2, false⟩, ⟨9, 6, true⟩,
    ⟨9, 7, true⟩, ⟨9, 8, true⟩, ⟨10, 0, false⟩, ⟨10, 3, false⟩, ⟨11, 0, false⟩, ⟨11, 3, false⟩]

theorem t4_12x9_ok : IsTiling 1 3 12 9 t4_12x9.toFinset ∧ FaultFree 1 3 12 9 t4_12x9.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `12×10` (`1×3` ブロック)。 -/
def t4_12x10 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 7, false⟩, ⟨1, 0, true⟩, ⟨1, 1, true⟩,
    ⟨1, 2, true⟩, ⟨1, 4, false⟩, ⟨1, 7, false⟩, ⟨2, 4, false⟩, ⟨2, 7, false⟩, ⟨3, 3, false⟩,
    ⟨3, 6, true⟩, ⟨3, 7, true⟩, ⟨3, 8, true⟩, ⟨3, 9, true⟩, ⟨4, 0, true⟩, ⟨4, 1, true⟩,
    ⟨4, 2, false⟩, ⟨4, 5, true⟩, ⟨5, 2, false⟩, ⟨6, 2, true⟩, ⟨6, 3, true⟩, ⟨6, 4, true⟩,
    ⟨6, 6, false⟩, ⟨6, 9, true⟩, ⟨7, 0, true⟩, ⟨7, 1, true⟩, ⟨7, 5, true⟩, ⟨7, 6, false⟩,
    ⟨8, 6, false⟩, ⟨9, 2, false⟩, ⟨9, 6, true⟩, ⟨9, 7, true⟩, ⟨9, 8, true⟩, ⟨9, 9, true⟩,
    ⟨10, 0, false⟩, ⟨10, 3, false⟩, ⟨11, 0, false⟩, ⟨11, 3, false⟩]

theorem t4_12x10_ok : IsTiling 1 3 12 10 t4_12x10.toFinset ∧ FaultFree 1 3 12 10 t4_12x10.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `12×11` (`1×3` ブロック)。 -/
def t4_12x11 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 7, true⟩, ⟨0, 8, false⟩, ⟨1, 0, true⟩,
    ⟨1, 1, true⟩, ⟨1, 2, true⟩, ⟨1, 4, false⟩, ⟨1, 8, false⟩, ⟨2, 4, false⟩, ⟨2, 8, false⟩,
    ⟨3, 3, false⟩, ⟨3, 6, true⟩, ⟨3, 7, true⟩, ⟨3, 8, true⟩, ⟨3, 9, true⟩, ⟨3, 10, true⟩,
    ⟨4, 0, true⟩, ⟨4, 1, true⟩, ⟨4, 2, false⟩, ⟨4, 5, true⟩, ⟨5, 2, false⟩, ⟨6, 2, true⟩,
    ⟨6, 3, true⟩, ⟨6, 4, true⟩, ⟨6, 6, false⟩, ⟨6, 9, true⟩, ⟨6, 10, true⟩, ⟨7, 0, true⟩,
    ⟨7, 1, true⟩, ⟨7, 5, true⟩, ⟨7, 6, false⟩, ⟨8, 6, false⟩, ⟨9, 2, false⟩, ⟨9, 6, true⟩,
    ⟨9, 7, true⟩, ⟨9, 8, true⟩, ⟨9, 9, true⟩, ⟨9, 10, true⟩, ⟨10, 0, false⟩, ⟨10, 3, false⟩,
    ⟨11, 0, false⟩, ⟨11, 3, false⟩]

theorem t4_12x11_ok : IsTiling 1 3 12 11 t4_12x11.toFinset ∧ FaultFree 1 3 12 11 t4_12x11.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `13×9` (`1×3` ブロック)。 -/
def t4_13x9 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨1, 3, true⟩,
    ⟨1, 4, true⟩, ⟨1, 5, true⟩, ⟨1, 6, false⟩, ⟨2, 6, false⟩, ⟨3, 0, true⟩, ⟨3, 1, true⟩,
    ⟨3, 2, true⟩, ⟨3, 6, false⟩, ⟨4, 3, true⟩, ⟨4, 4, true⟩, ⟨4, 5, true⟩, ⟨4, 6, false⟩,
    ⟨5, 6, false⟩, ⟨6, 0, true⟩, ⟨6, 1, true⟩, ⟨6, 2, true⟩, ⟨6, 6, false⟩, ⟨7, 3, true⟩,
    ⟨7, 4, false⟩, ⟨7, 7, true⟩, ⟨7, 8, true⟩, ⟨8, 4, true⟩, ⟨8, 5, true⟩, ⟨8, 6, true⟩,
    ⟨9, 0, false⟩, ⟨10, 0, true⟩, ⟨10, 1, false⟩, ⟨10, 7, true⟩, ⟨10, 8, true⟩, ⟨11, 1, false⟩,
    ⟨11, 4, false⟩, ⟨12, 1, false⟩, ⟨12, 4, false⟩]

theorem t4_13x9_ok : IsTiling 1 3 13 9 t4_13x9.toFinset ∧ FaultFree 1 3 13 9 t4_13x9.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `13×12` (`1×3` ブロック)。 -/
def t4_13x12 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩,
    ⟨1, 3, true⟩, ⟨1, 4, true⟩, ⟨1, 5, true⟩, ⟨1, 6, true⟩, ⟨1, 7, true⟩, ⟨1, 8, true⟩,
    ⟨1, 9, false⟩, ⟨2, 9, false⟩, ⟨3, 0, true⟩, ⟨3, 1, true⟩, ⟨3, 2, true⟩, ⟨3, 9, false⟩,
    ⟨4, 3, true⟩, ⟨4, 4, true⟩, ⟨4, 5, true⟩, ⟨4, 6, true⟩, ⟨4, 7, true⟩, ⟨4, 8, true⟩,
    ⟨4, 9, false⟩, ⟨5, 9, false⟩, ⟨6, 0, true⟩, ⟨6, 1, true⟩, ⟨6, 2, true⟩, ⟨6, 9, false⟩,
    ⟨7, 3, true⟩, ⟨7, 4, false⟩, ⟨7, 7, false⟩, ⟨7, 10, true⟩, ⟨7, 11, true⟩, ⟨8, 4, true⟩,
    ⟨8, 5, true⟩, ⟨8, 6, true⟩, ⟨8, 7, true⟩, ⟨8, 8, true⟩, ⟨8, 9, true⟩, ⟨9, 0, false⟩,
    ⟨10, 0, true⟩, ⟨10, 1, false⟩, ⟨10, 10, true⟩, ⟨10, 11, true⟩, ⟨11, 1, false⟩,
    ⟨11, 4, false⟩, ⟨11, 7, false⟩, ⟨12, 1, false⟩, ⟨12, 4, false⟩, ⟨12, 7, false⟩]

theorem t4_13x12_ok : IsTiling 1 3 13 12 t4_13x12.toFinset ∧ FaultFree 1 3 13 12 t4_13x12.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `13×15` (`1×3` ブロック)。 -/
def t4_13x15 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩,
    ⟨0, 12, false⟩, ⟨1, 3, true⟩, ⟨1, 4, true⟩, ⟨1, 5, true⟩, ⟨1, 6, true⟩, ⟨1, 7, true⟩,
    ⟨1, 8, true⟩, ⟨1, 9, true⟩, ⟨1, 10, true⟩, ⟨1, 11, true⟩, ⟨1, 12, false⟩, ⟨2, 12, false⟩,
    ⟨3, 0, true⟩, ⟨3, 1, true⟩, ⟨3, 2, true⟩, ⟨3, 12, false⟩, ⟨4, 3, true⟩, ⟨4, 4, true⟩,
    ⟨4, 5, true⟩, ⟨4, 6, true⟩, ⟨4, 7, true⟩, ⟨4, 8, true⟩, ⟨4, 9, true⟩, ⟨4, 10, true⟩,
    ⟨4, 11, true⟩, ⟨4, 12, false⟩, ⟨5, 12, false⟩, ⟨6, 0, true⟩, ⟨6, 1, true⟩, ⟨6, 2, true⟩,
    ⟨6, 12, false⟩, ⟨7, 3, true⟩, ⟨7, 4, false⟩, ⟨7, 7, false⟩, ⟨7, 10, false⟩, ⟨7, 13, true⟩,
    ⟨7, 14, true⟩, ⟨8, 4, true⟩, ⟨8, 5, true⟩, ⟨8, 6, true⟩, ⟨8, 7, true⟩, ⟨8, 8, true⟩,
    ⟨8, 9, true⟩, ⟨8, 10, true⟩, ⟨8, 11, true⟩, ⟨8, 12, true⟩, ⟨9, 0, false⟩, ⟨10, 0, true⟩,
    ⟨10, 1, false⟩, ⟨10, 13, true⟩, ⟨10, 14, true⟩, ⟨11, 1, false⟩, ⟨11, 4, false⟩,
    ⟨11, 7, false⟩, ⟨11, 10, false⟩, ⟨12, 1, false⟩, ⟨12, 4, false⟩, ⟨12, 7, false⟩,
    ⟨12, 10, false⟩]

theorem t4_13x15_ok : IsTiling 1 3 13 15 t4_13x15.toFinset ∧ FaultFree 1 3 13 15 t4_13x15.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四の `13×18` (`1×3` ブロック)。 -/
def t4_13x18 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩,
    ⟨0, 12, false⟩, ⟨0, 15, false⟩, ⟨1, 3, true⟩, ⟨1, 4, true⟩, ⟨1, 5, true⟩, ⟨1, 6, true⟩,
    ⟨1, 7, true⟩, ⟨1, 8, true⟩, ⟨1, 9, true⟩, ⟨1, 10, true⟩, ⟨1, 11, true⟩, ⟨1, 12, true⟩,
    ⟨1, 13, true⟩, ⟨1, 14, true⟩, ⟨1, 15, false⟩, ⟨2, 15, false⟩, ⟨3, 0, true⟩, ⟨3, 1, true⟩,
    ⟨3, 2, true⟩, ⟨3, 15, false⟩, ⟨4, 3, true⟩, ⟨4, 4, true⟩, ⟨4, 5, true⟩, ⟨4, 6, true⟩,
    ⟨4, 7, true⟩, ⟨4, 8, true⟩, ⟨4, 9, true⟩, ⟨4, 10, true⟩, ⟨4, 11, true⟩, ⟨4, 12, true⟩,
    ⟨4, 13, true⟩, ⟨4, 14, true⟩, ⟨4, 15, false⟩, ⟨5, 15, false⟩, ⟨6, 0, true⟩, ⟨6, 1, true⟩,
    ⟨6, 2, true⟩, ⟨6, 15, false⟩, ⟨7, 3, true⟩, ⟨7, 4, false⟩, ⟨7, 7, false⟩, ⟨7, 10, false⟩,
    ⟨7, 13, false⟩, ⟨7, 16, true⟩, ⟨7, 17, true⟩, ⟨8, 4, true⟩, ⟨8, 5, true⟩, ⟨8, 6, true⟩,
    ⟨8, 7, true⟩, ⟨8, 8, true⟩, ⟨8, 9, true⟩, ⟨8, 10, true⟩, ⟨8, 11, true⟩, ⟨8, 12, true⟩,
    ⟨8, 13, true⟩, ⟨8, 14, true⟩, ⟨8, 15, true⟩, ⟨9, 0, false⟩, ⟨10, 0, true⟩, ⟨10, 1, false⟩,
    ⟨10, 16, true⟩, ⟨10, 17, true⟩, ⟨11, 1, false⟩, ⟨11, 4, false⟩, ⟨11, 7, false⟩,
    ⟨11, 10, false⟩, ⟨11, 13, false⟩, ⟨12, 1, false⟩, ⟨12, 4, false⟩, ⟨12, 7, false⟩,
    ⟨12, 10, false⟩, ⟨12, 13, false⟩]

theorem t4_13x18_ok : IsTiling 1 3 13 18 t4_13x18.toFinset ∧ FaultFree 1 3 13 18 t4_13x18.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表四に描かれた敷き詰めの一覧 (縦, 横, 配置)。全部で 30 個。 -/
def table4 : List (ℕ × ℕ × List Brick) :=
  [(7, 9, t4_7x9), (7, 12, t4_7x12), (7, 15, t4_7x15), (7, 18, t4_7x18), (8, 9, t4_8x9),
    (8, 12, t4_8x12), (8, 15, t4_8x15), (8, 18, t4_8x18), (9, 7, t4_9x7), (9, 8, t4_9x8),
    (9, 9, t4_9x9), (9, 10, t4_9x10), (9, 11, t4_9x11), (10, 9, t4_10x9), (10, 12, t4_10x12),
    (10, 15, t4_10x15), (10, 18, t4_10x18), (11, 9, t4_11x9), (11, 12, t4_11x12),
    (11, 15, t4_11x15), (11, 18, t4_11x18), (12, 7, t4_12x7), (12, 8, t4_12x8), (12, 9, t4_12x9),
    (12, 10, t4_12x10), (12, 11, t4_12x11), (13, 9, t4_13x9), (13, 12, t4_13x12),
    (13, 15, t4_13x15), (13, 18, t4_13x18)]

/-- 表四の敷き詰めは、どれも `1×3` ブロックによる貫通線のない長方形である。 -/
theorem table4_ok : ∀ e ∈ table4, IsTiling 1 3 e.1 e.2.1 e.2.2.toFinset ∧ FaultFree 1 3 e.1 e.2.1 e.2.2.toFinset := by
  have h : (table4.all fun e => checkTiling 1 3 e.1 e.2.1 e.2.2 && checkFF 1 3 e.1 e.2.1 e.2.2) = true := by
    decide +kernel
  intro e he
  have h' := List.all_eq_true.mp h e he
  rw [Bool.and_eq_true] at h'
  exact check_sound (by decide) (by decide) h'.1 h'.2

theorem table4_length : table4.length = 30 := by decide

/-- 表四に載っている大きさ。 -/
theorem table4_sizes : table4.map (fun e => (e.1, e.2.1)) =
  [(7, 9), (7, 12), (7, 15), (7, 18), (8, 9), (8, 12), (8, 15), (8, 18), (9, 7), (9, 8), (9, 9),
    (9, 10), (9, 11), (10, 9), (10, 12), (10, 15), (10, 18), (11, 9), (11, 12), (11, 15),
    (11, 18), (12, 7), (12, 8), (12, 9), (12, 10), (12, 11), (13, 9), (13, 12), (13, 15),
    (13, 18)] := by
  decide +kernel

/-- 表五の `9×12` (`1×4` ブロック)。 -/
def t5_9x12 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨1, 4, true⟩, ⟨1, 5, false⟩, ⟨1, 9, true⟩, ⟨1, 10, true⟩, ⟨1, 11, true⟩, ⟨2, 5, true⟩,
    ⟨2, 6, true⟩, ⟨2, 7, true⟩, ⟨2, 8, true⟩, ⟨4, 0, false⟩, ⟨5, 0, true⟩, ⟨5, 1, false⟩,
    ⟨5, 9, true⟩, ⟨5, 10, true⟩, ⟨5, 11, true⟩, ⟨6, 1, false⟩, ⟨6, 5, false⟩, ⟨7, 1, false⟩,
    ⟨7, 5, false⟩, ⟨8, 1, false⟩, ⟨8, 5, false⟩]

theorem t5_9x12_ok : IsTiling 1 4 9 12 t5_9x12.toFinset ∧ FaultFree 1 4 9 12 t5_9x12.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `9×16` (`1×4` ブロック)。 -/
def t5_9x16 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨0, 12, false⟩, ⟨1, 4, true⟩, ⟨1, 5, false⟩, ⟨1, 9, false⟩, ⟨1, 13, true⟩, ⟨1, 14, true⟩,
    ⟨1, 15, true⟩, ⟨2, 5, true⟩, ⟨2, 6, true⟩, ⟨2, 7, true⟩, ⟨2, 8, true⟩, ⟨2, 9, true⟩,
    ⟨2, 10, true⟩, ⟨2, 11, true⟩, ⟨2, 12, true⟩, ⟨4, 0, false⟩, ⟨5, 0, true⟩, ⟨5, 1, false⟩,
    ⟨5, 13, true⟩, ⟨5, 14, true⟩, ⟨5, 15, true⟩, ⟨6, 1, false⟩, ⟨6, 5, false⟩, ⟨6, 9, false⟩,
    ⟨7, 1, false⟩, ⟨7, 5, false⟩, ⟨7, 9, false⟩, ⟨8, 1, false⟩, ⟨8, 5, false⟩, ⟨8, 9, false⟩]

theorem t5_9x16_ok : IsTiling 1 4 9 16 t5_9x16.toFinset ∧ FaultFree 1 4 9 16 t5_9x16.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `9×20` (`1×4` ブロック)。 -/
def t5_9x20 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨0, 12, false⟩, ⟨0, 16, false⟩, ⟨1, 4, true⟩, ⟨1, 5, false⟩, ⟨1, 9, false⟩, ⟨1, 13, false⟩,
    ⟨1, 17, true⟩, ⟨1, 18, true⟩, ⟨1, 19, true⟩, ⟨2, 5, true⟩, ⟨2, 6, true⟩, ⟨2, 7, true⟩,
    ⟨2, 8, true⟩, ⟨2, 9, true⟩, ⟨2, 10, true⟩, ⟨2, 11, true⟩, ⟨2, 12, true⟩, ⟨2, 13, true⟩,
    ⟨2, 14, true⟩, ⟨2, 15, true⟩, ⟨2, 16, true⟩, ⟨4, 0, false⟩, ⟨5, 0, true⟩, ⟨5, 1, false⟩,
    ⟨5, 17, true⟩, ⟨5, 18, true⟩, ⟨5, 19, true⟩, ⟨6, 1, false⟩, ⟨6, 5, false⟩, ⟨6, 9, false⟩,
    ⟨6, 13, false⟩, ⟨7, 1, false⟩, ⟨7, 5, false⟩, ⟨7, 9, false⟩, ⟨7, 13, false⟩, ⟨8, 1, false⟩,
    ⟨8, 5, false⟩, ⟨8, 9, false⟩, ⟨8, 13, false⟩]

theorem t5_9x20_ok : IsTiling 1 4 9 20 t5_9x20.toFinset ∧ FaultFree 1 4 9 20 t5_9x20.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `9×24` (`1×4` ブロック)。 -/
def t5_9x24 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨0, 12, false⟩, ⟨0, 16, false⟩, ⟨0, 20, false⟩, ⟨1, 4, true⟩, ⟨1, 5, false⟩, ⟨1, 9, false⟩,
    ⟨1, 13, false⟩, ⟨1, 17, false⟩, ⟨1, 21, true⟩, ⟨1, 22, true⟩, ⟨1, 23, true⟩, ⟨2, 5, true⟩,
    ⟨2, 6, true⟩, ⟨2, 7, true⟩, ⟨2, 8, true⟩, ⟨2, 9, true⟩, ⟨2, 10, true⟩, ⟨2, 11, true⟩,
    ⟨2, 12, true⟩, ⟨2, 13, true⟩, ⟨2, 14, true⟩, ⟨2, 15, true⟩, ⟨2, 16, true⟩, ⟨2, 17, true⟩,
    ⟨2, 18, true⟩, ⟨2, 19, true⟩, ⟨2, 20, true⟩, ⟨4, 0, false⟩, ⟨5, 0, true⟩, ⟨5, 1, false⟩,
    ⟨5, 21, true⟩, ⟨5, 22, true⟩, ⟨5, 23, true⟩, ⟨6, 1, false⟩, ⟨6, 5, false⟩, ⟨6, 9, false⟩,
    ⟨6, 13, false⟩, ⟨6, 17, false⟩, ⟨7, 1, false⟩, ⟨7, 5, false⟩, ⟨7, 9, false⟩, ⟨7, 13, false⟩,
    ⟨7, 17, false⟩, ⟨8, 1, false⟩, ⟨8, 5, false⟩, ⟨8, 9, false⟩, ⟨8, 13, false⟩, ⟨8, 17, false⟩]

theorem t5_9x24_ok : IsTiling 1 4 9 24 t5_9x24.toFinset ∧ FaultFree 1 4 9 24 t5_9x24.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `10×12` (`1×4` ブロック)。 -/
def t5_10x12 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨1, 4, false⟩, ⟨1, 8, false⟩, ⟨2, 4, true⟩, ⟨2, 5, false⟩, ⟨2, 9, true⟩, ⟨2, 10, true⟩,
    ⟨2, 11, true⟩, ⟨3, 5, true⟩, ⟨3, 6, true⟩, ⟨3, 7, true⟩, ⟨3, 8, true⟩, ⟨4, 0, false⟩,
    ⟨5, 0, false⟩, ⟨6, 0, true⟩, ⟨6, 1, false⟩, ⟨6, 9, true⟩, ⟨6, 10, true⟩, ⟨6, 11, true⟩,
    ⟨7, 1, false⟩, ⟨7, 5, false⟩, ⟨8, 1, false⟩, ⟨8, 5, false⟩, ⟨9, 1, false⟩, ⟨9, 5, false⟩]

theorem t5_10x12_ok : IsTiling 1 4 10 12 t5_10x12.toFinset ∧ FaultFree 1 4 10 12 t5_10x12.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `10×16` (`1×4` ブロック)。 -/
def t5_10x16 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨0, 12, false⟩, ⟨1, 4, false⟩, ⟨1, 8, false⟩, ⟨1, 12, false⟩, ⟨2, 4, true⟩, ⟨2, 5, false⟩,
    ⟨2, 9, false⟩, ⟨2, 13, true⟩, ⟨2, 14, true⟩, ⟨2, 15, true⟩, ⟨3, 5, true⟩, ⟨3, 6, true⟩,
    ⟨3, 7, true⟩, ⟨3, 8, true⟩, ⟨3, 9, true⟩, ⟨3, 10, true⟩, ⟨3, 11, true⟩, ⟨3, 12, true⟩,
    ⟨4, 0, false⟩, ⟨5, 0, false⟩, ⟨6, 0, true⟩, ⟨6, 1, false⟩, ⟨6, 13, true⟩, ⟨6, 14, true⟩,
    ⟨6, 15, true⟩, ⟨7, 1, false⟩, ⟨7, 5, false⟩, ⟨7, 9, false⟩, ⟨8, 1, false⟩, ⟨8, 5, false⟩,
    ⟨8, 9, false⟩, ⟨9, 1, false⟩, ⟨9, 5, false⟩, ⟨9, 9, false⟩]

theorem t5_10x16_ok : IsTiling 1 4 10 16 t5_10x16.toFinset ∧ FaultFree 1 4 10 16 t5_10x16.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `10×20` (`1×4` ブロック)。 -/
def t5_10x20 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨0, 12, false⟩, ⟨0, 16, false⟩, ⟨1, 4, false⟩, ⟨1, 8, false⟩, ⟨1, 12, false⟩, ⟨1, 16, false⟩,
    ⟨2, 4, true⟩, ⟨2, 5, false⟩, ⟨2, 9, false⟩, ⟨2, 13, false⟩, ⟨2, 17, true⟩, ⟨2, 18, true⟩,
    ⟨2, 19, true⟩, ⟨3, 5, true⟩, ⟨3, 6, true⟩, ⟨3, 7, true⟩, ⟨3, 8, true⟩, ⟨3, 9, true⟩,
    ⟨3, 10, true⟩, ⟨3, 11, true⟩, ⟨3, 12, true⟩, ⟨3, 13, true⟩, ⟨3, 14, true⟩, ⟨3, 15, true⟩,
    ⟨3, 16, true⟩, ⟨4, 0, false⟩, ⟨5, 0, false⟩, ⟨6, 0, true⟩, ⟨6, 1, false⟩, ⟨6, 17, true⟩,
    ⟨6, 18, true⟩, ⟨6, 19, true⟩, ⟨7, 1, false⟩, ⟨7, 5, false⟩, ⟨7, 9, false⟩, ⟨7, 13, false⟩,
    ⟨8, 1, false⟩, ⟨8, 5, false⟩, ⟨8, 9, false⟩, ⟨8, 13, false⟩, ⟨9, 1, false⟩, ⟨9, 5, false⟩,
    ⟨9, 9, false⟩, ⟨9, 13, false⟩]

theorem t5_10x20_ok : IsTiling 1 4 10 20 t5_10x20.toFinset ∧ FaultFree 1 4 10 20 t5_10x20.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `10×24` (`1×4` ブロック)。 -/
def t5_10x24 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨0, 12, false⟩, ⟨0, 16, false⟩, ⟨0, 20, false⟩, ⟨1, 4, false⟩, ⟨1, 8, false⟩, ⟨1, 12, false⟩,
    ⟨1, 16, false⟩, ⟨1, 20, false⟩, ⟨2, 4, true⟩, ⟨2, 5, false⟩, ⟨2, 9, false⟩, ⟨2, 13, false⟩,
    ⟨2, 17, false⟩, ⟨2, 21, true⟩, ⟨2, 22, true⟩, ⟨2, 23, true⟩, ⟨3, 5, true⟩, ⟨3, 6, true⟩,
    ⟨3, 7, true⟩, ⟨3, 8, true⟩, ⟨3, 9, true⟩, ⟨3, 10, true⟩, ⟨3, 11, true⟩, ⟨3, 12, true⟩,
    ⟨3, 13, true⟩, ⟨3, 14, true⟩, ⟨3, 15, true⟩, ⟨3, 16, true⟩, ⟨3, 17, true⟩, ⟨3, 18, true⟩,
    ⟨3, 19, true⟩, ⟨3, 20, true⟩, ⟨4, 0, false⟩, ⟨5, 0, false⟩, ⟨6, 0, true⟩, ⟨6, 1, false⟩,
    ⟨6, 21, true⟩, ⟨6, 22, true⟩, ⟨6, 23, true⟩, ⟨7, 1, false⟩, ⟨7, 5, false⟩, ⟨7, 9, false⟩,
    ⟨7, 13, false⟩, ⟨7, 17, false⟩, ⟨8, 1, false⟩, ⟨8, 5, false⟩, ⟨8, 9, false⟩, ⟨8, 13, false⟩,
    ⟨8, 17, false⟩, ⟨9, 1, false⟩, ⟨9, 5, false⟩, ⟨9, 9, false⟩, ⟨9, 13, false⟩, ⟨9, 17, false⟩]

theorem t5_10x24_ok : IsTiling 1 4 10 24 t5_10x24.toFinset ∧ FaultFree 1 4 10 24 t5_10x24.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `11×12` (`1×4` ブロック)。 -/
def t5_11x12 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨1, 4, false⟩, ⟨1, 8, false⟩, ⟨2, 4, false⟩, ⟨2, 8, false⟩, ⟨3, 4, true⟩, ⟨3, 5, false⟩,
    ⟨3, 9, true⟩, ⟨3, 10, true⟩, ⟨3, 11, true⟩, ⟨4, 0, false⟩, ⟨4, 5, true⟩, ⟨4, 6, true⟩,
    ⟨4, 7, true⟩, ⟨4, 8, true⟩, ⟨5, 0, false⟩, ⟨6, 0, false⟩, ⟨7, 0, true⟩, ⟨7, 1, false⟩,
    ⟨7, 9, true⟩, ⟨7, 10, true⟩, ⟨7, 11, true⟩, ⟨8, 1, false⟩, ⟨8, 5, false⟩, ⟨9, 1, false⟩,
    ⟨9, 5, false⟩, ⟨10, 1, false⟩, ⟨10, 5, false⟩]

theorem t5_11x12_ok : IsTiling 1 4 11 12 t5_11x12.toFinset ∧ FaultFree 1 4 11 12 t5_11x12.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `11×16` (`1×4` ブロック)。 -/
def t5_11x16 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨0, 12, false⟩, ⟨1, 4, false⟩, ⟨1, 8, false⟩, ⟨1, 12, false⟩, ⟨2, 4, false⟩, ⟨2, 8, false⟩,
    ⟨2, 12, false⟩, ⟨3, 4, true⟩, ⟨3, 5, false⟩, ⟨3, 9, false⟩, ⟨3, 13, true⟩, ⟨3, 14, true⟩,
    ⟨3, 15, true⟩, ⟨4, 0, false⟩, ⟨4, 5, true⟩, ⟨4, 6, true⟩, ⟨4, 7, true⟩, ⟨4, 8, true⟩,
    ⟨4, 9, true⟩, ⟨4, 10, true⟩, ⟨4, 11, true⟩, ⟨4, 12, true⟩, ⟨5, 0, false⟩, ⟨6, 0, false⟩,
    ⟨7, 0, true⟩, ⟨7, 1, false⟩, ⟨7, 13, true⟩, ⟨7, 14, true⟩, ⟨7, 15, true⟩, ⟨8, 1, false⟩,
    ⟨8, 5, false⟩, ⟨8, 9, false⟩, ⟨9, 1, false⟩, ⟨9, 5, false⟩, ⟨9, 9, false⟩, ⟨10, 1, false⟩,
    ⟨10, 5, false⟩, ⟨10, 9, false⟩]

theorem t5_11x16_ok : IsTiling 1 4 11 16 t5_11x16.toFinset ∧ FaultFree 1 4 11 16 t5_11x16.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `11×20` (`1×4` ブロック)。 -/
def t5_11x20 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨0, 12, false⟩, ⟨0, 16, false⟩, ⟨1, 4, false⟩, ⟨1, 8, false⟩, ⟨1, 12, false⟩, ⟨1, 16, false⟩,
    ⟨2, 4, false⟩, ⟨2, 8, false⟩, ⟨2, 12, false⟩, ⟨2, 16, false⟩, ⟨3, 4, true⟩, ⟨3, 5, false⟩,
    ⟨3, 9, false⟩, ⟨3, 13, false⟩, ⟨3, 17, true⟩, ⟨3, 18, true⟩, ⟨3, 19, true⟩, ⟨4, 0, false⟩,
    ⟨4, 5, true⟩, ⟨4, 6, true⟩, ⟨4, 7, true⟩, ⟨4, 8, true⟩, ⟨4, 9, true⟩, ⟨4, 10, true⟩,
    ⟨4, 11, true⟩, ⟨4, 12, true⟩, ⟨4, 13, true⟩, ⟨4, 14, true⟩, ⟨4, 15, true⟩, ⟨4, 16, true⟩,
    ⟨5, 0, false⟩, ⟨6, 0, false⟩, ⟨7, 0, true⟩, ⟨7, 1, false⟩, ⟨7, 17, true⟩, ⟨7, 18, true⟩,
    ⟨7, 19, true⟩, ⟨8, 1, false⟩, ⟨8, 5, false⟩, ⟨8, 9, false⟩, ⟨8, 13, false⟩, ⟨9, 1, false⟩,
    ⟨9, 5, false⟩, ⟨9, 9, false⟩, ⟨9, 13, false⟩, ⟨10, 1, false⟩, ⟨10, 5, false⟩, ⟨10, 9, false⟩,
    ⟨10, 13, false⟩]

theorem t5_11x20_ok : IsTiling 1 4 11 20 t5_11x20.toFinset ∧ FaultFree 1 4 11 20 t5_11x20.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `11×24` (`1×4` ブロック)。 -/
def t5_11x24 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨0, 12, false⟩, ⟨0, 16, false⟩, ⟨0, 20, false⟩, ⟨1, 4, false⟩, ⟨1, 8, false⟩, ⟨1, 12, false⟩,
    ⟨1, 16, false⟩, ⟨1, 20, false⟩, ⟨2, 4, false⟩, ⟨2, 8, false⟩, ⟨2, 12, false⟩, ⟨2, 16, false⟩,
    ⟨2, 20, false⟩, ⟨3, 4, true⟩, ⟨3, 5, false⟩, ⟨3, 9, false⟩, ⟨3, 13, false⟩, ⟨3, 17, false⟩,
    ⟨3, 21, true⟩, ⟨3, 22, true⟩, ⟨3, 23, true⟩, ⟨4, 0, false⟩, ⟨4, 5, true⟩, ⟨4, 6, true⟩,
    ⟨4, 7, true⟩, ⟨4, 8, true⟩, ⟨4, 9, true⟩, ⟨4, 10, true⟩, ⟨4, 11, true⟩, ⟨4, 12, true⟩,
    ⟨4, 13, true⟩, ⟨4, 14, true⟩, ⟨4, 15, true⟩, ⟨4, 16, true⟩, ⟨4, 17, true⟩, ⟨4, 18, true⟩,
    ⟨4, 19, true⟩, ⟨4, 20, true⟩, ⟨5, 0, false⟩, ⟨6, 0, false⟩, ⟨7, 0, true⟩, ⟨7, 1, false⟩,
    ⟨7, 21, true⟩, ⟨7, 22, true⟩, ⟨7, 23, true⟩, ⟨8, 1, false⟩, ⟨8, 5, false⟩, ⟨8, 9, false⟩,
    ⟨8, 13, false⟩, ⟨8, 17, false⟩, ⟨9, 1, false⟩, ⟨9, 5, false⟩, ⟨9, 9, false⟩, ⟨9, 13, false⟩,
    ⟨9, 17, false⟩, ⟨10, 1, false⟩, ⟨10, 5, false⟩, ⟨10, 9, false⟩, ⟨10, 13, false⟩,
    ⟨10, 17, false⟩]

theorem t5_11x24_ok : IsTiling 1 4 11 24 t5_11x24.toFinset ∧ FaultFree 1 4 11 24 t5_11x24.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `12×9` (`1×4` ブロック)。 -/
def t5_12x9 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 4, true⟩, ⟨0, 5, false⟩, ⟨1, 0, true⟩, ⟨1, 1, true⟩, ⟨1, 2, true⟩,
    ⟨1, 3, true⟩, ⟨1, 5, false⟩, ⟨2, 5, false⟩, ⟨3, 5, false⟩, ⟨4, 4, false⟩, ⟨4, 8, true⟩,
    ⟨5, 0, true⟩, ⟨5, 1, true⟩, ⟨5, 2, true⟩, ⟨5, 3, false⟩, ⟨5, 7, true⟩, ⟨6, 3, false⟩,
    ⟨7, 3, false⟩, ⟨8, 3, false⟩, ⟨8, 8, true⟩, ⟨9, 0, false⟩, ⟨9, 4, false⟩, ⟨10, 0, false⟩,
    ⟨10, 4, false⟩, ⟨11, 0, false⟩, ⟨11, 4, false⟩]

theorem t5_12x9_ok : IsTiling 1 4 12 9 t5_12x9.toFinset ∧ FaultFree 1 4 12 9 t5_12x9.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `12×10` (`1×4` ブロック)。 -/
def t5_12x10 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 4, true⟩, ⟨0, 5, true⟩, ⟨0, 6, false⟩, ⟨1, 0, true⟩, ⟨1, 1, true⟩,
    ⟨1, 2, true⟩, ⟨1, 3, true⟩, ⟨1, 6, false⟩, ⟨2, 6, false⟩, ⟨3, 6, false⟩, ⟨4, 4, false⟩,
    ⟨4, 8, true⟩, ⟨4, 9, true⟩, ⟨5, 0, true⟩, ⟨5, 1, true⟩, ⟨5, 2, true⟩, ⟨5, 3, false⟩,
    ⟨5, 7, true⟩, ⟨6, 3, false⟩, ⟨7, 3, false⟩, ⟨8, 3, false⟩, ⟨8, 8, true⟩, ⟨8, 9, true⟩,
    ⟨9, 0, false⟩, ⟨9, 4, false⟩, ⟨10, 0, false⟩, ⟨10, 4, false⟩, ⟨11, 0, false⟩, ⟨11, 4, false⟩]

theorem t5_12x10_ok : IsTiling 1 4 12 10 t5_12x10.toFinset ∧ FaultFree 1 4 12 10 t5_12x10.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `12×11` (`1×4` ブロック)。 -/
def t5_12x11 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 4, true⟩, ⟨0, 5, true⟩, ⟨0, 6, true⟩, ⟨0, 7, false⟩, ⟨1, 0, true⟩,
    ⟨1, 1, true⟩, ⟨1, 2, true⟩, ⟨1, 3, true⟩, ⟨1, 7, false⟩, ⟨2, 7, false⟩, ⟨3, 7, false⟩,
    ⟨4, 4, false⟩, ⟨4, 8, true⟩, ⟨4, 9, true⟩, ⟨4, 10, true⟩, ⟨5, 0, true⟩, ⟨5, 1, true⟩,
    ⟨5, 2, true⟩, ⟨5, 3, false⟩, ⟨5, 7, true⟩, ⟨6, 3, false⟩, ⟨7, 3, false⟩, ⟨8, 3, false⟩,
    ⟨8, 8, true⟩, ⟨8, 9, true⟩, ⟨8, 10, true⟩, ⟨9, 0, false⟩, ⟨9, 4, false⟩, ⟨10, 0, false⟩,
    ⟨10, 4, false⟩, ⟨11, 0, false⟩, ⟨11, 4, false⟩]

theorem t5_12x11_ok : IsTiling 1 4 12 11 t5_12x11.toFinset ∧ FaultFree 1 4 12 11 t5_12x11.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `12×12` (`1×4` ブロック)。 -/
def t5_12x12 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 4, true⟩, ⟨0, 5, false⟩, ⟨0, 9, true⟩, ⟨0, 10, true⟩, ⟨0, 11, true⟩,
    ⟨1, 0, false⟩, ⟨1, 5, false⟩, ⟨2, 0, false⟩, ⟨2, 5, false⟩, ⟨3, 0, true⟩, ⟨3, 1, true⟩,
    ⟨3, 2, true⟩, ⟨3, 3, true⟩, ⟨3, 5, false⟩, ⟨4, 4, true⟩, ⟨4, 5, true⟩, ⟨4, 6, true⟩,
    ⟨4, 7, true⟩, ⟨4, 8, false⟩, ⟨5, 8, true⟩, ⟨5, 9, true⟩, ⟨5, 10, true⟩, ⟨5, 11, true⟩,
    ⟨7, 0, false⟩, ⟨8, 0, true⟩, ⟨8, 1, true⟩, ⟨8, 2, true⟩, ⟨8, 3, false⟩, ⟨8, 7, true⟩,
    ⟨9, 3, false⟩, ⟨9, 8, false⟩, ⟨10, 3, false⟩, ⟨10, 8, false⟩, ⟨11, 3, false⟩, ⟨11, 8, false⟩]

theorem t5_12x12_ok : IsTiling 1 4 12 12 t5_12x12.toFinset ∧ FaultFree 1 4 12 12 t5_12x12.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `12×13` (`1×4` ブロック)。 -/
def t5_12x13 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 4, true⟩, ⟨0, 5, false⟩, ⟨0, 9, false⟩, ⟨1, 0, true⟩, ⟨1, 1, true⟩,
    ⟨1, 2, true⟩, ⟨1, 3, true⟩, ⟨1, 5, false⟩, ⟨1, 9, false⟩, ⟨2, 5, false⟩, ⟨2, 9, false⟩,
    ⟨3, 5, false⟩, ⟨3, 9, false⟩, ⟨4, 4, false⟩, ⟨4, 8, false⟩, ⟨4, 12, true⟩, ⟨5, 0, true⟩,
    ⟨5, 1, true⟩, ⟨5, 2, true⟩, ⟨5, 3, false⟩, ⟨5, 7, true⟩, ⟨5, 8, false⟩, ⟨6, 3, false⟩,
    ⟨6, 8, false⟩, ⟨7, 3, false⟩, ⟨7, 8, false⟩, ⟨8, 3, false⟩, ⟨8, 8, true⟩, ⟨8, 9, true⟩,
    ⟨8, 10, true⟩, ⟨8, 11, true⟩, ⟨8, 12, true⟩, ⟨9, 0, false⟩, ⟨9, 4, false⟩, ⟨10, 0, false⟩,
    ⟨10, 4, false⟩, ⟨11, 0, false⟩, ⟨11, 4, false⟩]

theorem t5_12x13_ok : IsTiling 1 4 12 13 t5_12x13.toFinset ∧ FaultFree 1 4 12 13 t5_12x13.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `12×14` (`1×4` ブロック)。 -/
def t5_12x14 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 4, true⟩, ⟨0, 5, false⟩, ⟨0, 9, true⟩, ⟨0, 10, false⟩, ⟨1, 0, true⟩,
    ⟨1, 1, true⟩, ⟨1, 2, true⟩, ⟨1, 3, true⟩, ⟨1, 5, false⟩, ⟨1, 10, false⟩, ⟨2, 5, false⟩,
    ⟨2, 10, false⟩, ⟨3, 5, false⟩, ⟨3, 10, false⟩, ⟨4, 4, false⟩, ⟨4, 8, false⟩, ⟨4, 12, true⟩,
    ⟨4, 13, true⟩, ⟨5, 0, true⟩, ⟨5, 1, true⟩, ⟨5, 2, true⟩, ⟨5, 3, false⟩, ⟨5, 7, true⟩,
    ⟨5, 8, false⟩, ⟨6, 3, false⟩, ⟨6, 8, false⟩, ⟨7, 3, false⟩, ⟨7, 8, false⟩, ⟨8, 3, false⟩,
    ⟨8, 8, true⟩, ⟨8, 9, true⟩, ⟨8, 10, true⟩, ⟨8, 11, true⟩, ⟨8, 12, true⟩, ⟨8, 13, true⟩,
    ⟨9, 0, false⟩, ⟨9, 4, false⟩, ⟨10, 0, false⟩, ⟨10, 4, false⟩, ⟨11, 0, false⟩, ⟨11, 4, false⟩]

theorem t5_12x14_ok : IsTiling 1 4 12 14 t5_12x14.toFinset ∧ FaultFree 1 4 12 14 t5_12x14.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `13×12` (`1×4` ブロック)。 -/
def t5_13x12 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨1, 4, true⟩, ⟨1, 5, true⟩, ⟨1, 6, true⟩, ⟨1, 7, true⟩, ⟨1, 8, false⟩, ⟨2, 8, false⟩,
    ⟨3, 8, false⟩, ⟨4, 0, true⟩, ⟨4, 1, true⟩, ⟨4, 2, true⟩, ⟨4, 3, true⟩, ⟨4, 8, false⟩,
    ⟨5, 4, true⟩, ⟨5, 5, false⟩, ⟨5, 9, true⟩, ⟨5, 10, true⟩, ⟨5, 11, true⟩, ⟨6, 5, true⟩,
    ⟨6, 6, true⟩, ⟨6, 7, true⟩, ⟨6, 8, true⟩, ⟨8, 0, false⟩, ⟨9, 0, true⟩, ⟨9, 1, false⟩,
    ⟨9, 9, true⟩, ⟨9, 10, true⟩, ⟨9, 11, true⟩, ⟨10, 1, false⟩, ⟨10, 5, false⟩, ⟨11, 1, false⟩,
    ⟨11, 5, false⟩, ⟨12, 1, false⟩, ⟨12, 5, false⟩]

theorem t5_13x12_ok : IsTiling 1 4 13 12 t5_13x12.toFinset ∧ FaultFree 1 4 13 12 t5_13x12.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `13×16` (`1×4` ブロック)。 -/
def t5_13x16 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨0, 12, false⟩, ⟨1, 4, true⟩, ⟨1, 5, true⟩, ⟨1, 6, true⟩, ⟨1, 7, true⟩, ⟨1, 8, false⟩,
    ⟨1, 12, false⟩, ⟨2, 8, false⟩, ⟨2, 12, false⟩, ⟨3, 8, false⟩, ⟨3, 12, false⟩, ⟨4, 0, true⟩,
    ⟨4, 1, true⟩, ⟨4, 2, true⟩, ⟨4, 3, true⟩, ⟨4, 8, false⟩, ⟨4, 12, false⟩, ⟨5, 4, true⟩,
    ⟨5, 5, false⟩, ⟨5, 9, false⟩, ⟨5, 13, true⟩, ⟨5, 14, true⟩, ⟨5, 15, true⟩, ⟨6, 5, true⟩,
    ⟨6, 6, true⟩, ⟨6, 7, true⟩, ⟨6, 8, true⟩, ⟨6, 9, true⟩, ⟨6, 10, true⟩, ⟨6, 11, true⟩,
    ⟨6, 12, true⟩, ⟨8, 0, false⟩, ⟨9, 0, true⟩, ⟨9, 1, false⟩, ⟨9, 13, true⟩, ⟨9, 14, true⟩,
    ⟨9, 15, true⟩, ⟨10, 1, false⟩, ⟨10, 5, false⟩, ⟨10, 9, false⟩, ⟨11, 1, false⟩,
    ⟨11, 5, false⟩, ⟨11, 9, false⟩, ⟨12, 1, false⟩, ⟨12, 5, false⟩, ⟨12, 9, false⟩]

theorem t5_13x16_ok : IsTiling 1 4 13 16 t5_13x16.toFinset ∧ FaultFree 1 4 13 16 t5_13x16.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `13×20` (`1×4` ブロック)。 -/
def t5_13x20 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨0, 12, false⟩, ⟨0, 16, false⟩, ⟨1, 4, true⟩, ⟨1, 5, true⟩, ⟨1, 6, true⟩, ⟨1, 7, true⟩,
    ⟨1, 8, false⟩, ⟨1, 12, false⟩, ⟨1, 16, false⟩, ⟨2, 8, false⟩, ⟨2, 12, false⟩, ⟨2, 16, false⟩,
    ⟨3, 8, false⟩, ⟨3, 12, false⟩, ⟨3, 16, false⟩, ⟨4, 0, true⟩, ⟨4, 1, true⟩, ⟨4, 2, true⟩,
    ⟨4, 3, true⟩, ⟨4, 8, false⟩, ⟨4, 12, false⟩, ⟨4, 16, false⟩, ⟨5, 4, true⟩, ⟨5, 5, false⟩,
    ⟨5, 9, false⟩, ⟨5, 13, false⟩, ⟨5, 17, true⟩, ⟨5, 18, true⟩, ⟨5, 19, true⟩, ⟨6, 5, true⟩,
    ⟨6, 6, true⟩, ⟨6, 7, true⟩, ⟨6, 8, true⟩, ⟨6, 9, true⟩, ⟨6, 10, true⟩, ⟨6, 11, true⟩,
    ⟨6, 12, true⟩, ⟨6, 13, true⟩, ⟨6, 14, true⟩, ⟨6, 15, true⟩, ⟨6, 16, true⟩, ⟨8, 0, false⟩,
    ⟨9, 0, true⟩, ⟨9, 1, false⟩, ⟨9, 17, true⟩, ⟨9, 18, true⟩, ⟨9, 19, true⟩, ⟨10, 1, false⟩,
    ⟨10, 5, false⟩, ⟨10, 9, false⟩, ⟨10, 13, false⟩, ⟨11, 1, false⟩, ⟨11, 5, false⟩,
    ⟨11, 9, false⟩, ⟨11, 13, false⟩, ⟨12, 1, false⟩, ⟨12, 5, false⟩, ⟨12, 9, false⟩,
    ⟨12, 13, false⟩]

theorem t5_13x20_ok : IsTiling 1 4 13 20 t5_13x20.toFinset ∧ FaultFree 1 4 13 20 t5_13x20.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `13×24` (`1×4` ブロック)。 -/
def t5_13x24 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨0, 12, false⟩, ⟨0, 16, false⟩, ⟨0, 20, false⟩, ⟨1, 4, true⟩, ⟨1, 5, true⟩, ⟨1, 6, true⟩,
    ⟨1, 7, true⟩, ⟨1, 8, false⟩, ⟨1, 12, false⟩, ⟨1, 16, false⟩, ⟨1, 20, false⟩, ⟨2, 8, false⟩,
    ⟨2, 12, false⟩, ⟨2, 16, false⟩, ⟨2, 20, false⟩, ⟨3, 8, false⟩, ⟨3, 12, false⟩,
    ⟨3, 16, false⟩, ⟨3, 20, false⟩, ⟨4, 0, true⟩, ⟨4, 1, true⟩, ⟨4, 2, true⟩, ⟨4, 3, true⟩,
    ⟨4, 8, false⟩, ⟨4, 12, false⟩, ⟨4, 16, false⟩, ⟨4, 20, false⟩, ⟨5, 4, true⟩, ⟨5, 5, false⟩,
    ⟨5, 9, false⟩, ⟨5, 13, false⟩, ⟨5, 17, false⟩, ⟨5, 21, true⟩, ⟨5, 22, true⟩, ⟨5, 23, true⟩,
    ⟨6, 5, true⟩, ⟨6, 6, true⟩, ⟨6, 7, true⟩, ⟨6, 8, true⟩, ⟨6, 9, true⟩, ⟨6, 10, true⟩,
    ⟨6, 11, true⟩, ⟨6, 12, true⟩, ⟨6, 13, true⟩, ⟨6, 14, true⟩, ⟨6, 15, true⟩, ⟨6, 16, true⟩,
    ⟨6, 17, true⟩, ⟨6, 18, true⟩, ⟨6, 19, true⟩, ⟨6, 20, true⟩, ⟨8, 0, false⟩, ⟨9, 0, true⟩,
    ⟨9, 1, false⟩, ⟨9, 21, true⟩, ⟨9, 22, true⟩, ⟨9, 23, true⟩, ⟨10, 1, false⟩, ⟨10, 5, false⟩,
    ⟨10, 9, false⟩, ⟨10, 13, false⟩, ⟨10, 17, false⟩, ⟨11, 1, false⟩, ⟨11, 5, false⟩,
    ⟨11, 9, false⟩, ⟨11, 13, false⟩, ⟨11, 17, false⟩, ⟨12, 1, false⟩, ⟨12, 5, false⟩,
    ⟨12, 9, false⟩, ⟨12, 13, false⟩, ⟨12, 17, false⟩]

theorem t5_13x24_ok : IsTiling 1 4 13 24 t5_13x24.toFinset ∧ FaultFree 1 4 13 24 t5_13x24.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `14×12` (`1×4` ブロック)。 -/
def t5_14x12 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨1, 4, false⟩, ⟨1, 8, false⟩, ⟨2, 4, true⟩, ⟨2, 5, true⟩, ⟨2, 6, true⟩, ⟨2, 7, true⟩,
    ⟨2, 8, false⟩, ⟨3, 8, false⟩, ⟨4, 0, false⟩, ⟨4, 8, false⟩, ⟨5, 0, true⟩, ⟨5, 1, true⟩,
    ⟨5, 2, true⟩, ⟨5, 3, true⟩, ⟨5, 8, false⟩, ⟨6, 4, true⟩, ⟨6, 5, false⟩, ⟨6, 9, true⟩,
    ⟨6, 10, true⟩, ⟨6, 11, true⟩, ⟨7, 5, true⟩, ⟨7, 6, true⟩, ⟨7, 7, true⟩, ⟨7, 8, true⟩,
    ⟨9, 0, false⟩, ⟨10, 0, true⟩, ⟨10, 1, false⟩, ⟨10, 9, true⟩, ⟨10, 10, true⟩, ⟨10, 11, true⟩,
    ⟨11, 1, false⟩, ⟨11, 5, false⟩, ⟨12, 1, false⟩, ⟨12, 5, false⟩, ⟨13, 1, false⟩,
    ⟨13, 5, false⟩]

theorem t5_14x12_ok : IsTiling 1 4 14 12 t5_14x12.toFinset ∧ FaultFree 1 4 14 12 t5_14x12.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `14×16` (`1×4` ブロック)。 -/
def t5_14x16 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨0, 12, false⟩, ⟨1, 4, false⟩, ⟨1, 8, false⟩, ⟨1, 12, false⟩, ⟨2, 4, true⟩, ⟨2, 5, true⟩,
    ⟨2, 6, true⟩, ⟨2, 7, true⟩, ⟨2, 8, false⟩, ⟨2, 12, false⟩, ⟨3, 8, false⟩, ⟨3, 12, false⟩,
    ⟨4, 0, false⟩, ⟨4, 8, false⟩, ⟨4, 12, false⟩, ⟨5, 0, true⟩, ⟨5, 1, true⟩, ⟨5, 2, true⟩,
    ⟨5, 3, true⟩, ⟨5, 8, false⟩, ⟨5, 12, false⟩, ⟨6, 4, true⟩, ⟨6, 5, false⟩, ⟨6, 9, false⟩,
    ⟨6, 13, true⟩, ⟨6, 14, true⟩, ⟨6, 15, true⟩, ⟨7, 5, true⟩, ⟨7, 6, true⟩, ⟨7, 7, true⟩,
    ⟨7, 8, true⟩, ⟨7, 9, true⟩, ⟨7, 10, true⟩, ⟨7, 11, true⟩, ⟨7, 12, true⟩, ⟨9, 0, false⟩,
    ⟨10, 0, true⟩, ⟨10, 1, false⟩, ⟨10, 13, true⟩, ⟨10, 14, true⟩, ⟨10, 15, true⟩,
    ⟨11, 1, false⟩, ⟨11, 5, false⟩, ⟨11, 9, false⟩, ⟨12, 1, false⟩, ⟨12, 5, false⟩,
    ⟨12, 9, false⟩, ⟨13, 1, false⟩, ⟨13, 5, false⟩, ⟨13, 9, false⟩]

theorem t5_14x16_ok : IsTiling 1 4 14 16 t5_14x16.toFinset ∧ FaultFree 1 4 14 16 t5_14x16.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `14×20` (`1×4` ブロック)。 -/
def t5_14x20 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨0, 12, false⟩, ⟨0, 16, false⟩, ⟨1, 4, false⟩, ⟨1, 8, false⟩, ⟨1, 12, false⟩, ⟨1, 16, false⟩,
    ⟨2, 4, true⟩, ⟨2, 5, true⟩, ⟨2, 6, true⟩, ⟨2, 7, true⟩, ⟨2, 8, false⟩, ⟨2, 12, false⟩,
    ⟨2, 16, false⟩, ⟨3, 8, false⟩, ⟨3, 12, false⟩, ⟨3, 16, false⟩, ⟨4, 0, false⟩, ⟨4, 8, false⟩,
    ⟨4, 12, false⟩, ⟨4, 16, false⟩, ⟨5, 0, true⟩, ⟨5, 1, true⟩, ⟨5, 2, true⟩, ⟨5, 3, true⟩,
    ⟨5, 8, false⟩, ⟨5, 12, false⟩, ⟨5, 16, false⟩, ⟨6, 4, true⟩, ⟨6, 5, false⟩, ⟨6, 9, false⟩,
    ⟨6, 13, false⟩, ⟨6, 17, true⟩, ⟨6, 18, true⟩, ⟨6, 19, true⟩, ⟨7, 5, true⟩, ⟨7, 6, true⟩,
    ⟨7, 7, true⟩, ⟨7, 8, true⟩, ⟨7, 9, true⟩, ⟨7, 10, true⟩, ⟨7, 11, true⟩, ⟨7, 12, true⟩,
    ⟨7, 13, true⟩, ⟨7, 14, true⟩, ⟨7, 15, true⟩, ⟨7, 16, true⟩, ⟨9, 0, false⟩, ⟨10, 0, true⟩,
    ⟨10, 1, false⟩, ⟨10, 17, true⟩, ⟨10, 18, true⟩, ⟨10, 19, true⟩, ⟨11, 1, false⟩,
    ⟨11, 5, false⟩, ⟨11, 9, false⟩, ⟨11, 13, false⟩, ⟨12, 1, false⟩, ⟨12, 5, false⟩,
    ⟨12, 9, false⟩, ⟨12, 13, false⟩, ⟨13, 1, false⟩, ⟨13, 5, false⟩, ⟨13, 9, false⟩,
    ⟨13, 13, false⟩]

theorem t5_14x20_ok : IsTiling 1 4 14 20 t5_14x20.toFinset ∧ FaultFree 1 4 14 20 t5_14x20.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `14×24` (`1×4` ブロック)。 -/
def t5_14x24 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨0, 12, false⟩, ⟨0, 16, false⟩, ⟨0, 20, false⟩, ⟨1, 4, false⟩, ⟨1, 8, false⟩, ⟨1, 12, false⟩,
    ⟨1, 16, false⟩, ⟨1, 20, false⟩, ⟨2, 4, true⟩, ⟨2, 5, true⟩, ⟨2, 6, true⟩, ⟨2, 7, true⟩,
    ⟨2, 8, false⟩, ⟨2, 12, false⟩, ⟨2, 16, false⟩, ⟨2, 20, false⟩, ⟨3, 8, false⟩, ⟨3, 12, false⟩,
    ⟨3, 16, false⟩, ⟨3, 20, false⟩, ⟨4, 0, false⟩, ⟨4, 8, false⟩, ⟨4, 12, false⟩, ⟨4, 16, false⟩,
    ⟨4, 20, false⟩, ⟨5, 0, true⟩, ⟨5, 1, true⟩, ⟨5, 2, true⟩, ⟨5, 3, true⟩, ⟨5, 8, false⟩,
    ⟨5, 12, false⟩, ⟨5, 16, false⟩, ⟨5, 20, false⟩, ⟨6, 4, true⟩, ⟨6, 5, false⟩, ⟨6, 9, false⟩,
    ⟨6, 13, false⟩, ⟨6, 17, false⟩, ⟨6, 21, true⟩, ⟨6, 22, true⟩, ⟨6, 23, true⟩, ⟨7, 5, true⟩,
    ⟨7, 6, true⟩, ⟨7, 7, true⟩, ⟨7, 8, true⟩, ⟨7, 9, true⟩, ⟨7, 10, true⟩, ⟨7, 11, true⟩,
    ⟨7, 12, true⟩, ⟨7, 13, true⟩, ⟨7, 14, true⟩, ⟨7, 15, true⟩, ⟨7, 16, true⟩, ⟨7, 17, true⟩,
    ⟨7, 18, true⟩, ⟨7, 19, true⟩, ⟨7, 20, true⟩, ⟨9, 0, false⟩, ⟨10, 0, true⟩, ⟨10, 1, false⟩,
    ⟨10, 21, true⟩, ⟨10, 22, true⟩, ⟨10, 23, true⟩, ⟨11, 1, false⟩, ⟨11, 5, false⟩,
    ⟨11, 9, false⟩, ⟨11, 13, false⟩, ⟨11, 17, false⟩, ⟨12, 1, false⟩, ⟨12, 5, false⟩,
    ⟨12, 9, false⟩, ⟨12, 13, false⟩, ⟨12, 17, false⟩, ⟨13, 1, false⟩, ⟨13, 5, false⟩,
    ⟨13, 9, false⟩, ⟨13, 13, false⟩, ⟨13, 17, false⟩]

theorem t5_14x24_ok : IsTiling 1 4 14 24 t5_14x24.toFinset ∧ FaultFree 1 4 14 24 t5_14x24.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `15×12` (`1×4` ブロック)。 -/
def t5_15x12 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨1, 4, false⟩, ⟨1, 8, false⟩, ⟨2, 4, false⟩, ⟨2, 8, false⟩, ⟨3, 4, true⟩, ⟨3, 5, true⟩,
    ⟨3, 6, true⟩, ⟨3, 7, true⟩, ⟨3, 8, false⟩, ⟨4, 0, false⟩, ⟨4, 8, false⟩, ⟨5, 0, false⟩,
    ⟨5, 8, false⟩, ⟨6, 0, true⟩, ⟨6, 1, true⟩, ⟨6, 2, true⟩, ⟨6, 3, true⟩, ⟨6, 8, false⟩,
    ⟨7, 4, true⟩, ⟨7, 5, false⟩, ⟨7, 9, true⟩, ⟨7, 10, true⟩, ⟨7, 11, true⟩, ⟨8, 5, true⟩,
    ⟨8, 6, true⟩, ⟨8, 7, true⟩, ⟨8, 8, true⟩, ⟨10, 0, false⟩, ⟨11, 0, true⟩, ⟨11, 1, false⟩,
    ⟨11, 9, true⟩, ⟨11, 10, true⟩, ⟨11, 11, true⟩, ⟨12, 1, false⟩, ⟨12, 5, false⟩,
    ⟨13, 1, false⟩, ⟨13, 5, false⟩, ⟨14, 1, false⟩, ⟨14, 5, false⟩]

theorem t5_15x12_ok : IsTiling 1 4 15 12 t5_15x12.toFinset ∧ FaultFree 1 4 15 12 t5_15x12.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `15×16` (`1×4` ブロック)。 -/
def t5_15x16 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨0, 12, false⟩, ⟨1, 4, false⟩, ⟨1, 8, false⟩, ⟨1, 12, false⟩, ⟨2, 4, false⟩, ⟨2, 8, false⟩,
    ⟨2, 12, false⟩, ⟨3, 4, true⟩, ⟨3, 5, true⟩, ⟨3, 6, true⟩, ⟨3, 7, true⟩, ⟨3, 8, false⟩,
    ⟨3, 12, false⟩, ⟨4, 0, false⟩, ⟨4, 8, false⟩, ⟨4, 12, false⟩, ⟨5, 0, false⟩, ⟨5, 8, false⟩,
    ⟨5, 12, false⟩, ⟨6, 0, true⟩, ⟨6, 1, true⟩, ⟨6, 2, true⟩, ⟨6, 3, true⟩, ⟨6, 8, false⟩,
    ⟨6, 12, false⟩, ⟨7, 4, true⟩, ⟨7, 5, false⟩, ⟨7, 9, false⟩, ⟨7, 13, true⟩, ⟨7, 14, true⟩,
    ⟨7, 15, true⟩, ⟨8, 5, true⟩, ⟨8, 6, true⟩, ⟨8, 7, true⟩, ⟨8, 8, true⟩, ⟨8, 9, true⟩,
    ⟨8, 10, true⟩, ⟨8, 11, true⟩, ⟨8, 12, true⟩, ⟨10, 0, false⟩, ⟨11, 0, true⟩, ⟨11, 1, false⟩,
    ⟨11, 13, true⟩, ⟨11, 14, true⟩, ⟨11, 15, true⟩, ⟨12, 1, false⟩, ⟨12, 5, false⟩,
    ⟨12, 9, false⟩, ⟨13, 1, false⟩, ⟨13, 5, false⟩, ⟨13, 9, false⟩, ⟨14, 1, false⟩,
    ⟨14, 5, false⟩, ⟨14, 9, false⟩]

theorem t5_15x16_ok : IsTiling 1 4 15 16 t5_15x16.toFinset ∧ FaultFree 1 4 15 16 t5_15x16.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `15×20` (`1×4` ブロック)。 -/
def t5_15x20 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨0, 12, false⟩, ⟨0, 16, false⟩, ⟨1, 4, false⟩, ⟨1, 8, false⟩, ⟨1, 12, false⟩, ⟨1, 16, false⟩,
    ⟨2, 4, false⟩, ⟨2, 8, false⟩, ⟨2, 12, false⟩, ⟨2, 16, false⟩, ⟨3, 4, true⟩, ⟨3, 5, true⟩,
    ⟨3, 6, true⟩, ⟨3, 7, true⟩, ⟨3, 8, false⟩, ⟨3, 12, false⟩, ⟨3, 16, false⟩, ⟨4, 0, false⟩,
    ⟨4, 8, false⟩, ⟨4, 12, false⟩, ⟨4, 16, false⟩, ⟨5, 0, false⟩, ⟨5, 8, false⟩, ⟨5, 12, false⟩,
    ⟨5, 16, false⟩, ⟨6, 0, true⟩, ⟨6, 1, true⟩, ⟨6, 2, true⟩, ⟨6, 3, true⟩, ⟨6, 8, false⟩,
    ⟨6, 12, false⟩, ⟨6, 16, false⟩, ⟨7, 4, true⟩, ⟨7, 5, false⟩, ⟨7, 9, false⟩, ⟨7, 13, false⟩,
    ⟨7, 17, true⟩, ⟨7, 18, true⟩, ⟨7, 19, true⟩, ⟨8, 5, true⟩, ⟨8, 6, true⟩, ⟨8, 7, true⟩,
    ⟨8, 8, true⟩, ⟨8, 9, true⟩, ⟨8, 10, true⟩, ⟨8, 11, true⟩, ⟨8, 12, true⟩, ⟨8, 13, true⟩,
    ⟨8, 14, true⟩, ⟨8, 15, true⟩, ⟨8, 16, true⟩, ⟨10, 0, false⟩, ⟨11, 0, true⟩, ⟨11, 1, false⟩,
    ⟨11, 17, true⟩, ⟨11, 18, true⟩, ⟨11, 19, true⟩, ⟨12, 1, false⟩, ⟨12, 5, false⟩,
    ⟨12, 9, false⟩, ⟨12, 13, false⟩, ⟨13, 1, false⟩, ⟨13, 5, false⟩, ⟨13, 9, false⟩,
    ⟨13, 13, false⟩, ⟨14, 1, false⟩, ⟨14, 5, false⟩, ⟨14, 9, false⟩, ⟨14, 13, false⟩]

theorem t5_15x20_ok : IsTiling 1 4 15 20 t5_15x20.toFinset ∧ FaultFree 1 4 15 20 t5_15x20.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五の `15×24` (`1×4` ブロック)。 -/
def t5_15x24 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, true⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 8, false⟩,
    ⟨0, 12, false⟩, ⟨0, 16, false⟩, ⟨0, 20, false⟩, ⟨1, 4, false⟩, ⟨1, 8, false⟩, ⟨1, 12, false⟩,
    ⟨1, 16, false⟩, ⟨1, 20, false⟩, ⟨2, 4, false⟩, ⟨2, 8, false⟩, ⟨2, 12, false⟩, ⟨2, 16, false⟩,
    ⟨2, 20, false⟩, ⟨3, 4, true⟩, ⟨3, 5, true⟩, ⟨3, 6, true⟩, ⟨3, 7, true⟩, ⟨3, 8, false⟩,
    ⟨3, 12, false⟩, ⟨3, 16, false⟩, ⟨3, 20, false⟩, ⟨4, 0, false⟩, ⟨4, 8, false⟩, ⟨4, 12, false⟩,
    ⟨4, 16, false⟩, ⟨4, 20, false⟩, ⟨5, 0, false⟩, ⟨5, 8, false⟩, ⟨5, 12, false⟩, ⟨5, 16, false⟩,
    ⟨5, 20, false⟩, ⟨6, 0, true⟩, ⟨6, 1, true⟩, ⟨6, 2, true⟩, ⟨6, 3, true⟩, ⟨6, 8, false⟩,
    ⟨6, 12, false⟩, ⟨6, 16, false⟩, ⟨6, 20, false⟩, ⟨7, 4, true⟩, ⟨7, 5, false⟩, ⟨7, 9, false⟩,
    ⟨7, 13, false⟩, ⟨7, 17, false⟩, ⟨7, 21, true⟩, ⟨7, 22, true⟩, ⟨7, 23, true⟩, ⟨8, 5, true⟩,
    ⟨8, 6, true⟩, ⟨8, 7, true⟩, ⟨8, 8, true⟩, ⟨8, 9, true⟩, ⟨8, 10, true⟩, ⟨8, 11, true⟩,
    ⟨8, 12, true⟩, ⟨8, 13, true⟩, ⟨8, 14, true⟩, ⟨8, 15, true⟩, ⟨8, 16, true⟩, ⟨8, 17, true⟩,
    ⟨8, 18, true⟩, ⟨8, 19, true⟩, ⟨8, 20, true⟩, ⟨10, 0, false⟩, ⟨11, 0, true⟩, ⟨11, 1, false⟩,
    ⟨11, 21, true⟩, ⟨11, 22, true⟩, ⟨11, 23, true⟩, ⟨12, 1, false⟩, ⟨12, 5, false⟩,
    ⟨12, 9, false⟩, ⟨12, 13, false⟩, ⟨12, 17, false⟩, ⟨13, 1, false⟩, ⟨13, 5, false⟩,
    ⟨13, 9, false⟩, ⟨13, 13, false⟩, ⟨13, 17, false⟩, ⟨14, 1, false⟩, ⟨14, 5, false⟩,
    ⟨14, 9, false⟩, ⟨14, 13, false⟩, ⟨14, 17, false⟩]

theorem t5_15x24_ok : IsTiling 1 4 15 24 t5_15x24.toFinset ∧ FaultFree 1 4 15 24 t5_15x24.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表五に描かれた敷き詰めの一覧 (縦, 横, 配置)。全部で 30 個。 -/
def table5 : List (ℕ × ℕ × List Brick) :=
  [(9, 12, t5_9x12), (9, 16, t5_9x16), (9, 20, t5_9x20), (9, 24, t5_9x24), (10, 12, t5_10x12),
    (10, 16, t5_10x16), (10, 20, t5_10x20), (10, 24, t5_10x24), (11, 12, t5_11x12),
    (11, 16, t5_11x16), (11, 20, t5_11x20), (11, 24, t5_11x24), (12, 9, t5_12x9),
    (12, 10, t5_12x10), (12, 11, t5_12x11), (12, 12, t5_12x12), (12, 13, t5_12x13),
    (12, 14, t5_12x14), (13, 12, t5_13x12), (13, 16, t5_13x16), (13, 20, t5_13x20),
    (13, 24, t5_13x24), (14, 12, t5_14x12), (14, 16, t5_14x16), (14, 20, t5_14x20),
    (14, 24, t5_14x24), (15, 12, t5_15x12), (15, 16, t5_15x16), (15, 20, t5_15x20),
    (15, 24, t5_15x24)]

/-- 表五の敷き詰めは、どれも `1×4` ブロックによる貫通線のない長方形である。 -/
theorem table5_ok : ∀ e ∈ table5, IsTiling 1 4 e.1 e.2.1 e.2.2.toFinset ∧ FaultFree 1 4 e.1 e.2.1 e.2.2.toFinset := by
  have h : (table5.all fun e => checkTiling 1 4 e.1 e.2.1 e.2.2 && checkFF 1 4 e.1 e.2.1 e.2.2) = true := by
    decide +kernel
  intro e he
  have h' := List.all_eq_true.mp h e he
  rw [Bool.and_eq_true] at h'
  exact check_sound (by decide) (by decide) h'.1 h'.2

theorem table5_length : table5.length = 30 := by decide

/-- 表五に載っている大きさ。 -/
theorem table5_sizes : table5.map (fun e => (e.1, e.2.1)) =
  [(9, 12), (9, 16), (9, 20), (9, 24), (10, 12), (10, 16), (10, 20), (10, 24), (11, 12),
    (11, 16), (11, 20), (11, 24), (12, 9), (12, 10), (12, 11), (12, 12), (12, 13), (12, 14),
    (13, 12), (13, 16), (13, 20), (13, 24), (14, 12), (14, 16), (14, 20), (14, 24), (15, 12),
    (15, 16), (15, 20), (15, 24)] := by
  decide +kernel

/-- 表六の `11×18` (`2×3` ブロック)。 -/
def t6_11x18 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨2, 6, true⟩, ⟨2, 8, false⟩, ⟨2, 11, false⟩, ⟨2, 14, true⟩, ⟨2, 16, true⟩,
    ⟨3, 0, false⟩, ⟨3, 3, false⟩, ⟨4, 8, true⟩, ⟨4, 10, true⟩, ⟨4, 12, true⟩, ⟨5, 0, true⟩,
    ⟨5, 2, false⟩, ⟨5, 5, false⟩, ⟨5, 14, true⟩, ⟨5, 16, true⟩, ⟨7, 2, false⟩, ⟨7, 5, false⟩,
    ⟨7, 8, false⟩, ⟨7, 11, false⟩, ⟨8, 0, true⟩, ⟨8, 14, true⟩, ⟨8, 16, true⟩, ⟨9, 2, false⟩,
    ⟨9, 5, false⟩, ⟨9, 8, false⟩, ⟨9, 11, false⟩]

theorem t6_11x18_ok : IsTiling 2 3 11 18 t6_11x18.toFinset ∧ FaultFree 2 3 11 18 t6_11x18.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `11×24` (`2×3` ブロック)。 -/
def t6_11x24 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨0, 18, false⟩, ⟨0, 21, false⟩, ⟨2, 6, true⟩, ⟨2, 8, false⟩, ⟨2, 11, false⟩,
    ⟨2, 14, false⟩, ⟨2, 17, false⟩, ⟨2, 20, true⟩, ⟨2, 22, true⟩, ⟨3, 0, false⟩, ⟨3, 3, false⟩,
    ⟨4, 8, true⟩, ⟨4, 10, true⟩, ⟨4, 12, true⟩, ⟨4, 14, true⟩, ⟨4, 16, true⟩, ⟨4, 18, true⟩,
    ⟨5, 0, true⟩, ⟨5, 2, false⟩, ⟨5, 5, false⟩, ⟨5, 20, true⟩, ⟨5, 22, true⟩, ⟨7, 2, false⟩,
    ⟨7, 5, false⟩, ⟨7, 8, false⟩, ⟨7, 11, false⟩, ⟨7, 14, false⟩, ⟨7, 17, false⟩, ⟨8, 0, true⟩,
    ⟨8, 20, true⟩, ⟨8, 22, true⟩, ⟨9, 2, false⟩, ⟨9, 5, false⟩, ⟨9, 8, false⟩, ⟨9, 11, false⟩,
    ⟨9, 14, false⟩, ⟨9, 17, false⟩]

theorem t6_11x24_ok : IsTiling 2 3 11 24 t6_11x24.toFinset ∧ FaultFree 2 3 11 24 t6_11x24.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `11×30` (`2×3` ブロック)。 -/
def t6_11x30 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨0, 18, false⟩, ⟨0, 21, false⟩, ⟨0, 24, false⟩, ⟨0, 27, false⟩, ⟨2, 6, true⟩,
    ⟨2, 8, false⟩, ⟨2, 11, false⟩, ⟨2, 14, false⟩, ⟨2, 17, false⟩, ⟨2, 20, false⟩,
    ⟨2, 23, false⟩, ⟨2, 26, true⟩, ⟨2, 28, true⟩, ⟨3, 0, false⟩, ⟨3, 3, false⟩, ⟨4, 8, true⟩,
    ⟨4, 10, true⟩, ⟨4, 12, true⟩, ⟨4, 14, true⟩, ⟨4, 16, true⟩, ⟨4, 18, true⟩, ⟨4, 20, true⟩,
    ⟨4, 22, true⟩, ⟨4, 24, true⟩, ⟨5, 0, true⟩, ⟨5, 2, false⟩, ⟨5, 5, false⟩, ⟨5, 26, true⟩,
    ⟨5, 28, true⟩, ⟨7, 2, false⟩, ⟨7, 5, false⟩, ⟨7, 8, false⟩, ⟨7, 11, false⟩, ⟨7, 14, false⟩,
    ⟨7, 17, false⟩, ⟨7, 20, false⟩, ⟨7, 23, false⟩, ⟨8, 0, true⟩, ⟨8, 26, true⟩, ⟨8, 28, true⟩,
    ⟨9, 2, false⟩, ⟨9, 5, false⟩, ⟨9, 8, false⟩, ⟨9, 11, false⟩, ⟨9, 14, false⟩, ⟨9, 17, false⟩,
    ⟨9, 20, false⟩, ⟨9, 23, false⟩]

theorem t6_11x30_ok : IsTiling 2 3 11 30 t6_11x30.toFinset ∧ FaultFree 2 3 11 30 t6_11x30.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `11×36` (`2×3` ブロック)。 -/
def t6_11x36 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨0, 18, false⟩, ⟨0, 21, false⟩, ⟨0, 24, false⟩, ⟨0, 27, false⟩,
    ⟨0, 30, false⟩, ⟨0, 33, false⟩, ⟨2, 6, true⟩, ⟨2, 8, false⟩, ⟨2, 11, false⟩, ⟨2, 14, false⟩,
    ⟨2, 17, false⟩, ⟨2, 20, false⟩, ⟨2, 23, false⟩, ⟨2, 26, false⟩, ⟨2, 29, false⟩,
    ⟨2, 32, true⟩, ⟨2, 34, true⟩, ⟨3, 0, false⟩, ⟨3, 3, false⟩, ⟨4, 8, true⟩, ⟨4, 10, true⟩,
    ⟨4, 12, true⟩, ⟨4, 14, true⟩, ⟨4, 16, true⟩, ⟨4, 18, true⟩, ⟨4, 20, true⟩, ⟨4, 22, true⟩,
    ⟨4, 24, true⟩, ⟨4, 26, true⟩, ⟨4, 28, true⟩, ⟨4, 30, true⟩, ⟨5, 0, true⟩, ⟨5, 2, false⟩,
    ⟨5, 5, false⟩, ⟨5, 32, true⟩, ⟨5, 34, true⟩, ⟨7, 2, false⟩, ⟨7, 5, false⟩, ⟨7, 8, false⟩,
    ⟨7, 11, false⟩, ⟨7, 14, false⟩, ⟨7, 17, false⟩, ⟨7, 20, false⟩, ⟨7, 23, false⟩,
    ⟨7, 26, false⟩, ⟨7, 29, false⟩, ⟨8, 0, true⟩, ⟨8, 32, true⟩, ⟨8, 34, true⟩, ⟨9, 2, false⟩,
    ⟨9, 5, false⟩, ⟨9, 8, false⟩, ⟨9, 11, false⟩, ⟨9, 14, false⟩, ⟨9, 17, false⟩, ⟨9, 20, false⟩,
    ⟨9, 23, false⟩, ⟨9, 26, false⟩, ⟨9, 29, false⟩]

theorem t6_11x36_ok : IsTiling 2 3 11 36 t6_11x36.toFinset ∧ FaultFree 2 3 11 36 t6_11x36.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `13×18` (`2×3` ブロック)。 -/
def t6_13x18 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨2, 6, false⟩, ⟨2, 9, false⟩, ⟨2, 12, false⟩, ⟨2, 15, false⟩, ⟨3, 0, false⟩,
    ⟨3, 3, false⟩, ⟨4, 6, true⟩, ⟨4, 8, false⟩, ⟨4, 11, false⟩, ⟨4, 14, true⟩, ⟨4, 16, true⟩,
    ⟨5, 0, false⟩, ⟨5, 3, false⟩, ⟨6, 8, true⟩, ⟨6, 10, true⟩, ⟨6, 12, true⟩, ⟨7, 0, true⟩,
    ⟨7, 2, false⟩, ⟨7, 5, false⟩, ⟨7, 14, true⟩, ⟨7, 16, true⟩, ⟨9, 2, false⟩, ⟨9, 5, false⟩,
    ⟨9, 8, false⟩, ⟨9, 11, false⟩, ⟨10, 0, true⟩, ⟨10, 14, true⟩, ⟨10, 16, true⟩, ⟨11, 2, false⟩,
    ⟨11, 5, false⟩, ⟨11, 8, false⟩, ⟨11, 11, false⟩]

theorem t6_13x18_ok : IsTiling 2 3 13 18 t6_13x18.toFinset ∧ FaultFree 2 3 13 18 t6_13x18.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `13×24` (`2×3` ブロック)。 -/
def t6_13x24 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨0, 18, false⟩, ⟨0, 21, false⟩, ⟨2, 6, false⟩, ⟨2, 9, false⟩, ⟨2, 12, false⟩,
    ⟨2, 15, false⟩, ⟨2, 18, false⟩, ⟨2, 21, false⟩, ⟨3, 0, false⟩, ⟨3, 3, false⟩, ⟨4, 6, true⟩,
    ⟨4, 8, false⟩, ⟨4, 11, false⟩, ⟨4, 14, false⟩, ⟨4, 17, false⟩, ⟨4, 20, true⟩, ⟨4, 22, true⟩,
    ⟨5, 0, false⟩, ⟨5, 3, false⟩, ⟨6, 8, true⟩, ⟨6, 10, true⟩, ⟨6, 12, true⟩, ⟨6, 14, true⟩,
    ⟨6, 16, true⟩, ⟨6, 18, true⟩, ⟨7, 0, true⟩, ⟨7, 2, false⟩, ⟨7, 5, false⟩, ⟨7, 20, true⟩,
    ⟨7, 22, true⟩, ⟨9, 2, false⟩, ⟨9, 5, false⟩, ⟨9, 8, false⟩, ⟨9, 11, false⟩, ⟨9, 14, false⟩,
    ⟨9, 17, false⟩, ⟨10, 0, true⟩, ⟨10, 20, true⟩, ⟨10, 22, true⟩, ⟨11, 2, false⟩,
    ⟨11, 5, false⟩, ⟨11, 8, false⟩, ⟨11, 11, false⟩, ⟨11, 14, false⟩, ⟨11, 17, false⟩]

theorem t6_13x24_ok : IsTiling 2 3 13 24 t6_13x24.toFinset ∧ FaultFree 2 3 13 24 t6_13x24.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `13×30` (`2×3` ブロック)。 -/
def t6_13x30 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨0, 18, false⟩, ⟨0, 21, false⟩, ⟨0, 24, false⟩, ⟨0, 27, false⟩,
    ⟨2, 6, false⟩, ⟨2, 9, false⟩, ⟨2, 12, false⟩, ⟨2, 15, false⟩, ⟨2, 18, false⟩, ⟨2, 21, false⟩,
    ⟨2, 24, false⟩, ⟨2, 27, false⟩, ⟨3, 0, false⟩, ⟨3, 3, false⟩, ⟨4, 6, true⟩, ⟨4, 8, false⟩,
    ⟨4, 11, false⟩, ⟨4, 14, false⟩, ⟨4, 17, false⟩, ⟨4, 20, false⟩, ⟨4, 23, false⟩,
    ⟨4, 26, true⟩, ⟨4, 28, true⟩, ⟨5, 0, false⟩, ⟨5, 3, false⟩, ⟨6, 8, true⟩, ⟨6, 10, true⟩,
    ⟨6, 12, true⟩, ⟨6, 14, true⟩, ⟨6, 16, true⟩, ⟨6, 18, true⟩, ⟨6, 20, true⟩, ⟨6, 22, true⟩,
    ⟨6, 24, true⟩, ⟨7, 0, true⟩, ⟨7, 2, false⟩, ⟨7, 5, false⟩, ⟨7, 26, true⟩, ⟨7, 28, true⟩,
    ⟨9, 2, false⟩, ⟨9, 5, false⟩, ⟨9, 8, false⟩, ⟨9, 11, false⟩, ⟨9, 14, false⟩, ⟨9, 17, false⟩,
    ⟨9, 20, false⟩, ⟨9, 23, false⟩, ⟨10, 0, true⟩, ⟨10, 26, true⟩, ⟨10, 28, true⟩,
    ⟨11, 2, false⟩, ⟨11, 5, false⟩, ⟨11, 8, false⟩, ⟨11, 11, false⟩, ⟨11, 14, false⟩,
    ⟨11, 17, false⟩, ⟨11, 20, false⟩, ⟨11, 23, false⟩]

theorem t6_13x30_ok : IsTiling 2 3 13 30 t6_13x30.toFinset ∧ FaultFree 2 3 13 30 t6_13x30.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `13×36` (`2×3` ブロック)。 -/
def t6_13x36 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨0, 18, false⟩, ⟨0, 21, false⟩, ⟨0, 24, false⟩, ⟨0, 27, false⟩,
    ⟨0, 30, false⟩, ⟨0, 33, false⟩, ⟨2, 6, false⟩, ⟨2, 9, false⟩, ⟨2, 12, false⟩, ⟨2, 15, false⟩,
    ⟨2, 18, false⟩, ⟨2, 21, false⟩, ⟨2, 24, false⟩, ⟨2, 27, false⟩, ⟨2, 30, false⟩,
    ⟨2, 33, false⟩, ⟨3, 0, false⟩, ⟨3, 3, false⟩, ⟨4, 6, true⟩, ⟨4, 8, false⟩, ⟨4, 11, false⟩,
    ⟨4, 14, false⟩, ⟨4, 17, false⟩, ⟨4, 20, false⟩, ⟨4, 23, false⟩, ⟨4, 26, false⟩,
    ⟨4, 29, false⟩, ⟨4, 32, true⟩, ⟨4, 34, true⟩, ⟨5, 0, false⟩, ⟨5, 3, false⟩, ⟨6, 8, true⟩,
    ⟨6, 10, true⟩, ⟨6, 12, true⟩, ⟨6, 14, true⟩, ⟨6, 16, true⟩, ⟨6, 18, true⟩, ⟨6, 20, true⟩,
    ⟨6, 22, true⟩, ⟨6, 24, true⟩, ⟨6, 26, true⟩, ⟨6, 28, true⟩, ⟨6, 30, true⟩, ⟨7, 0, true⟩,
    ⟨7, 2, false⟩, ⟨7, 5, false⟩, ⟨7, 32, true⟩, ⟨7, 34, true⟩, ⟨9, 2, false⟩, ⟨9, 5, false⟩,
    ⟨9, 8, false⟩, ⟨9, 11, false⟩, ⟨9, 14, false⟩, ⟨9, 17, false⟩, ⟨9, 20, false⟩,
    ⟨9, 23, false⟩, ⟨9, 26, false⟩, ⟨9, 29, false⟩, ⟨10, 0, true⟩, ⟨10, 32, true⟩,
    ⟨10, 34, true⟩, ⟨11, 2, false⟩, ⟨11, 5, false⟩, ⟨11, 8, false⟩, ⟨11, 11, false⟩,
    ⟨11, 14, false⟩, ⟨11, 17, false⟩, ⟨11, 20, false⟩, ⟨11, 23, false⟩, ⟨11, 26, false⟩,
    ⟨11, 29, false⟩]

theorem t6_13x36_ok : IsTiling 2 3 13 36 t6_13x36.toFinset ∧ FaultFree 2 3 13 36 t6_13x36.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `14×15` (`2×3` ブロック)。 -/
def t6_14x15 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨2, 6, true⟩, ⟨2, 8, false⟩, ⟨2, 11, true⟩, ⟨2, 13, true⟩, ⟨3, 0, false⟩, ⟨3, 3, false⟩,
    ⟨4, 8, false⟩, ⟨5, 0, true⟩, ⟨5, 2, false⟩, ⟨5, 5, false⟩, ⟨5, 11, true⟩, ⟨5, 13, true⟩,
    ⟨6, 8, false⟩, ⟨7, 2, true⟩, ⟨7, 4, true⟩, ⟨7, 6, true⟩, ⟨8, 0, true⟩, ⟨8, 8, false⟩,
    ⟨8, 11, true⟩, ⟨8, 13, true⟩, ⟨10, 2, false⟩, ⟨10, 5, false⟩, ⟨10, 8, false⟩, ⟨11, 0, true⟩,
    ⟨11, 11, true⟩, ⟨11, 13, true⟩, ⟨12, 2, false⟩, ⟨12, 5, false⟩, ⟨12, 8, false⟩]

theorem t6_14x15_ok : IsTiling 2 3 14 15 t6_14x15.toFinset ∧ FaultFree 2 3 14 15 t6_14x15.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `14×18` (`2×3` ブロック)。 -/
def t6_14x18 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨2, 6, true⟩, ⟨2, 8, false⟩, ⟨2, 11, false⟩, ⟨2, 14, true⟩, ⟨2, 16, true⟩,
    ⟨3, 0, false⟩, ⟨3, 3, false⟩, ⟨4, 8, false⟩, ⟨4, 11, false⟩, ⟨5, 0, true⟩, ⟨5, 2, false⟩,
    ⟨5, 5, false⟩, ⟨5, 14, true⟩, ⟨5, 16, true⟩, ⟨6, 8, false⟩, ⟨6, 11, false⟩, ⟨7, 2, true⟩,
    ⟨7, 4, true⟩, ⟨7, 6, true⟩, ⟨8, 0, true⟩, ⟨8, 8, false⟩, ⟨8, 11, false⟩, ⟨8, 14, true⟩,
    ⟨8, 16, true⟩, ⟨10, 2, false⟩, ⟨10, 5, false⟩, ⟨10, 8, false⟩, ⟨10, 11, false⟩,
    ⟨11, 0, true⟩, ⟨11, 14, true⟩, ⟨11, 16, true⟩, ⟨12, 2, false⟩, ⟨12, 5, false⟩,
    ⟨12, 8, false⟩, ⟨12, 11, false⟩]

theorem t6_14x18_ok : IsTiling 2 3 14 18 t6_14x18.toFinset ∧ FaultFree 2 3 14 18 t6_14x18.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `14×21` (`2×3` ブロック)。 -/
def t6_14x21 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨0, 18, false⟩, ⟨2, 6, true⟩, ⟨2, 8, false⟩, ⟨2, 11, false⟩, ⟨2, 14, false⟩,
    ⟨2, 17, true⟩, ⟨2, 19, true⟩, ⟨3, 0, false⟩, ⟨3, 3, false⟩, ⟨4, 8, false⟩, ⟨4, 11, false⟩,
    ⟨4, 14, false⟩, ⟨5, 0, true⟩, ⟨5, 2, false⟩, ⟨5, 5, false⟩, ⟨5, 17, true⟩, ⟨5, 19, true⟩,
    ⟨6, 8, false⟩, ⟨6, 11, false⟩, ⟨6, 14, false⟩, ⟨7, 2, true⟩, ⟨7, 4, true⟩, ⟨7, 6, true⟩,
    ⟨8, 0, true⟩, ⟨8, 8, false⟩, ⟨8, 11, false⟩, ⟨8, 14, false⟩, ⟨8, 17, true⟩, ⟨8, 19, true⟩,
    ⟨10, 2, false⟩, ⟨10, 5, false⟩, ⟨10, 8, false⟩, ⟨10, 11, false⟩, ⟨10, 14, false⟩,
    ⟨11, 0, true⟩, ⟨11, 17, true⟩, ⟨11, 19, true⟩, ⟨12, 2, false⟩, ⟨12, 5, false⟩,
    ⟨12, 8, false⟩, ⟨12, 11, false⟩, ⟨12, 14, false⟩]

theorem t6_14x21_ok : IsTiling 2 3 14 21 t6_14x21.toFinset ∧ FaultFree 2 3 14 21 t6_14x21.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `14×24` (`2×3` ブロック)。 -/
def t6_14x24 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨0, 18, false⟩, ⟨0, 21, false⟩, ⟨2, 6, true⟩, ⟨2, 8, false⟩, ⟨2, 11, false⟩,
    ⟨2, 14, false⟩, ⟨2, 17, false⟩, ⟨2, 20, true⟩, ⟨2, 22, true⟩, ⟨3, 0, false⟩, ⟨3, 3, false⟩,
    ⟨4, 8, false⟩, ⟨4, 11, false⟩, ⟨4, 14, false⟩, ⟨4, 17, false⟩, ⟨5, 0, true⟩, ⟨5, 2, false⟩,
    ⟨5, 5, false⟩, ⟨5, 20, true⟩, ⟨5, 22, true⟩, ⟨6, 8, false⟩, ⟨6, 11, false⟩, ⟨6, 14, false⟩,
    ⟨6, 17, false⟩, ⟨7, 2, true⟩, ⟨7, 4, true⟩, ⟨7, 6, true⟩, ⟨8, 0, true⟩, ⟨8, 8, false⟩,
    ⟨8, 11, false⟩, ⟨8, 14, false⟩, ⟨8, 17, false⟩, ⟨8, 20, true⟩, ⟨8, 22, true⟩, ⟨10, 2, false⟩,
    ⟨10, 5, false⟩, ⟨10, 8, false⟩, ⟨10, 11, false⟩, ⟨10, 14, false⟩, ⟨10, 17, false⟩,
    ⟨11, 0, true⟩, ⟨11, 20, true⟩, ⟨11, 22, true⟩, ⟨12, 2, false⟩, ⟨12, 5, false⟩,
    ⟨12, 8, false⟩, ⟨12, 11, false⟩, ⟨12, 14, false⟩, ⟨12, 17, false⟩]

theorem t6_14x24_ok : IsTiling 2 3 14 24 t6_14x24.toFinset ∧ FaultFree 2 3 14 24 t6_14x24.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `14×27` (`2×3` ブロック)。 -/
def t6_14x27 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨0, 18, false⟩, ⟨0, 21, false⟩, ⟨0, 24, false⟩, ⟨2, 6, true⟩, ⟨2, 8, false⟩,
    ⟨2, 11, false⟩, ⟨2, 14, false⟩, ⟨2, 17, false⟩, ⟨2, 20, false⟩, ⟨2, 23, true⟩, ⟨2, 25, true⟩,
    ⟨3, 0, false⟩, ⟨3, 3, false⟩, ⟨4, 8, false⟩, ⟨4, 11, false⟩, ⟨4, 14, false⟩, ⟨4, 17, false⟩,
    ⟨4, 20, false⟩, ⟨5, 0, true⟩, ⟨5, 2, false⟩, ⟨5, 5, false⟩, ⟨5, 23, true⟩, ⟨5, 25, true⟩,
    ⟨6, 8, false⟩, ⟨6, 11, false⟩, ⟨6, 14, false⟩, ⟨6, 17, false⟩, ⟨6, 20, false⟩, ⟨7, 2, true⟩,
    ⟨7, 4, true⟩, ⟨7, 6, true⟩, ⟨8, 0, true⟩, ⟨8, 8, false⟩, ⟨8, 11, false⟩, ⟨8, 14, false⟩,
    ⟨8, 17, false⟩, ⟨8, 20, false⟩, ⟨8, 23, true⟩, ⟨8, 25, true⟩, ⟨10, 2, false⟩, ⟨10, 5, false⟩,
    ⟨10, 8, false⟩, ⟨10, 11, false⟩, ⟨10, 14, false⟩, ⟨10, 17, false⟩, ⟨10, 20, false⟩,
    ⟨11, 0, true⟩, ⟨11, 23, true⟩, ⟨11, 25, true⟩, ⟨12, 2, false⟩, ⟨12, 5, false⟩,
    ⟨12, 8, false⟩, ⟨12, 11, false⟩, ⟨12, 14, false⟩, ⟨12, 17, false⟩, ⟨12, 20, false⟩]

theorem t6_14x27_ok : IsTiling 2 3 14 27 t6_14x27.toFinset ∧ FaultFree 2 3 14 27 t6_14x27.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `15×14` (`2×3` ブロック)。 -/
def t6_15x14 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, true⟩, ⟨0, 11, false⟩, ⟨2, 0, true⟩,
    ⟨2, 2, true⟩, ⟨2, 4, false⟩, ⟨2, 7, true⟩, ⟨2, 11, false⟩, ⟨3, 9, true⟩, ⟨4, 4, false⟩,
    ⟨4, 11, false⟩, ⟨5, 0, true⟩, ⟨5, 2, true⟩, ⟨5, 7, true⟩, ⟨6, 4, false⟩, ⟨6, 9, false⟩,
    ⟨6, 12, true⟩, ⟨8, 0, true⟩, ⟨8, 2, true⟩, ⟨8, 4, true⟩, ⟨8, 6, true⟩, ⟨8, 8, true⟩,
    ⟨8, 10, true⟩, ⟨9, 12, true⟩, ⟨11, 0, false⟩, ⟨11, 3, false⟩, ⟨11, 6, false⟩, ⟨11, 9, false⟩,
    ⟨12, 12, true⟩, ⟨13, 0, false⟩, ⟨13, 3, false⟩, ⟨13, 6, false⟩, ⟨13, 9, false⟩]

theorem t6_15x14_ok : IsTiling 2 3 15 14 t6_15x14.toFinset ∧ FaultFree 2 3 15 14 t6_15x14.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `15×16` (`2×3` ブロック)。 -/
def t6_15x16 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, true⟩, ⟨0, 11, true⟩, ⟨0, 13, false⟩,
    ⟨2, 0, true⟩, ⟨2, 2, true⟩, ⟨2, 4, false⟩, ⟨2, 7, true⟩, ⟨2, 13, false⟩, ⟨3, 9, true⟩,
    ⟨3, 11, true⟩, ⟨4, 4, false⟩, ⟨4, 13, false⟩, ⟨5, 0, true⟩, ⟨5, 2, true⟩, ⟨5, 7, true⟩,
    ⟨6, 4, false⟩, ⟨6, 9, false⟩, ⟨6, 12, true⟩, ⟨6, 14, true⟩, ⟨8, 0, true⟩, ⟨8, 2, true⟩,
    ⟨8, 4, true⟩, ⟨8, 6, true⟩, ⟨8, 8, true⟩, ⟨8, 10, true⟩, ⟨9, 12, true⟩, ⟨9, 14, true⟩,
    ⟨11, 0, false⟩, ⟨11, 3, false⟩, ⟨11, 6, false⟩, ⟨11, 9, false⟩, ⟨12, 12, true⟩,
    ⟨12, 14, true⟩, ⟨13, 0, false⟩, ⟨13, 3, false⟩, ⟨13, 6, false⟩, ⟨13, 9, false⟩]

theorem t6_15x16_ok : IsTiling 2 3 15 16 t6_15x16.toFinset ∧ FaultFree 2 3 15 16 t6_15x16.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `15×18` (`2×3` ブロック)。 -/
def t6_15x18 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, true⟩, ⟨0, 11, true⟩, ⟨0, 13, true⟩,
    ⟨0, 15, false⟩, ⟨2, 0, true⟩, ⟨2, 2, true⟩, ⟨2, 4, false⟩, ⟨2, 7, true⟩, ⟨2, 15, false⟩,
    ⟨3, 9, true⟩, ⟨3, 11, true⟩, ⟨3, 13, true⟩, ⟨4, 4, false⟩, ⟨4, 15, false⟩, ⟨5, 0, true⟩,
    ⟨5, 2, true⟩, ⟨5, 7, true⟩, ⟨6, 4, false⟩, ⟨6, 9, false⟩, ⟨6, 12, true⟩, ⟨6, 14, true⟩,
    ⟨6, 16, true⟩, ⟨8, 0, true⟩, ⟨8, 2, true⟩, ⟨8, 4, true⟩, ⟨8, 6, true⟩, ⟨8, 8, true⟩,
    ⟨8, 10, true⟩, ⟨9, 12, true⟩, ⟨9, 14, true⟩, ⟨9, 16, true⟩, ⟨11, 0, false⟩, ⟨11, 3, false⟩,
    ⟨11, 6, false⟩, ⟨11, 9, false⟩, ⟨12, 12, true⟩, ⟨12, 14, true⟩, ⟨12, 16, true⟩,
    ⟨13, 0, false⟩, ⟨13, 3, false⟩, ⟨13, 6, false⟩, ⟨13, 9, false⟩]

theorem t6_15x18_ok : IsTiling 2 3 15 18 t6_15x18.toFinset ∧ FaultFree 2 3 15 18 t6_15x18.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `15×20` (`2×3` ブロック)。 -/
def t6_15x20 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, true⟩, ⟨0, 11, true⟩, ⟨0, 13, true⟩,
    ⟨0, 15, true⟩, ⟨0, 17, false⟩, ⟨2, 0, true⟩, ⟨2, 2, true⟩, ⟨2, 4, false⟩, ⟨2, 7, true⟩,
    ⟨2, 17, false⟩, ⟨3, 9, true⟩, ⟨3, 11, true⟩, ⟨3, 13, true⟩, ⟨3, 15, true⟩, ⟨4, 4, false⟩,
    ⟨4, 17, false⟩, ⟨5, 0, true⟩, ⟨5, 2, true⟩, ⟨5, 7, true⟩, ⟨6, 4, false⟩, ⟨6, 9, false⟩,
    ⟨6, 12, true⟩, ⟨6, 14, true⟩, ⟨6, 16, true⟩, ⟨6, 18, true⟩, ⟨8, 0, true⟩, ⟨8, 2, true⟩,
    ⟨8, 4, true⟩, ⟨8, 6, true⟩, ⟨8, 8, true⟩, ⟨8, 10, true⟩, ⟨9, 12, true⟩, ⟨9, 14, true⟩,
    ⟨9, 16, true⟩, ⟨9, 18, true⟩, ⟨11, 0, false⟩, ⟨11, 3, false⟩, ⟨11, 6, false⟩, ⟨11, 9, false⟩,
    ⟨12, 12, true⟩, ⟨12, 14, true⟩, ⟨12, 16, true⟩, ⟨12, 18, true⟩, ⟨13, 0, false⟩,
    ⟨13, 3, false⟩, ⟨13, 6, false⟩, ⟨13, 9, false⟩]

theorem t6_15x20_ok : IsTiling 2 3 15 20 t6_15x20.toFinset ∧ FaultFree 2 3 15 20 t6_15x20.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `15×22` (`2×3` ブロック)。 -/
def t6_15x22 : List Brick :=
  [⟨0, 0, false⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, true⟩, ⟨0, 11, true⟩, ⟨0, 13, true⟩,
    ⟨0, 15, true⟩, ⟨0, 17, true⟩, ⟨0, 19, false⟩, ⟨2, 0, true⟩, ⟨2, 2, true⟩, ⟨2, 4, false⟩,
    ⟨2, 7, true⟩, ⟨2, 19, false⟩, ⟨3, 9, true⟩, ⟨3, 11, true⟩, ⟨3, 13, true⟩, ⟨3, 15, true⟩,
    ⟨3, 17, true⟩, ⟨4, 4, false⟩, ⟨4, 19, false⟩, ⟨5, 0, true⟩, ⟨5, 2, true⟩, ⟨5, 7, true⟩,
    ⟨6, 4, false⟩, ⟨6, 9, false⟩, ⟨6, 12, true⟩, ⟨6, 14, true⟩, ⟨6, 16, true⟩, ⟨6, 18, true⟩,
    ⟨6, 20, true⟩, ⟨8, 0, true⟩, ⟨8, 2, true⟩, ⟨8, 4, true⟩, ⟨8, 6, true⟩, ⟨8, 8, true⟩,
    ⟨8, 10, true⟩, ⟨9, 12, true⟩, ⟨9, 14, true⟩, ⟨9, 16, true⟩, ⟨9, 18, true⟩, ⟨9, 20, true⟩,
    ⟨11, 0, false⟩, ⟨11, 3, false⟩, ⟨11, 6, false⟩, ⟨11, 9, false⟩, ⟨12, 12, true⟩,
    ⟨12, 14, true⟩, ⟨12, 16, true⟩, ⟨12, 18, true⟩, ⟨12, 20, true⟩, ⟨13, 0, false⟩,
    ⟨13, 3, false⟩, ⟨13, 6, false⟩, ⟨13, 9, false⟩]

theorem t6_15x22_ok : IsTiling 2 3 15 22 t6_15x22.toFinset ∧ FaultFree 2 3 15 22 t6_15x22.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `16×15` (`2×3` ブロック)。 -/
def t6_16x15 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨2, 6, false⟩, ⟨2, 9, false⟩, ⟨2, 12, false⟩, ⟨3, 0, false⟩, ⟨3, 3, false⟩, ⟨4, 6, true⟩,
    ⟨4, 8, false⟩, ⟨4, 11, true⟩, ⟨4, 13, true⟩, ⟨5, 0, false⟩, ⟨5, 3, false⟩, ⟨6, 8, false⟩,
    ⟨7, 0, true⟩, ⟨7, 2, false⟩, ⟨7, 5, false⟩, ⟨7, 11, true⟩, ⟨7, 13, true⟩, ⟨8, 8, false⟩,
    ⟨9, 2, true⟩, ⟨9, 4, true⟩, ⟨9, 6, true⟩, ⟨10, 0, true⟩, ⟨10, 8, false⟩, ⟨10, 11, true⟩,
    ⟨10, 13, true⟩, ⟨12, 2, false⟩, ⟨12, 5, false⟩, ⟨12, 8, false⟩, ⟨13, 0, true⟩,
    ⟨13, 11, true⟩, ⟨13, 13, true⟩, ⟨14, 2, false⟩, ⟨14, 5, false⟩, ⟨14, 8, false⟩]

theorem t6_16x15_ok : IsTiling 2 3 16 15 t6_16x15.toFinset ∧ FaultFree 2 3 16 15 t6_16x15.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `16×18` (`2×3` ブロック)。 -/
def t6_16x18 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨2, 6, false⟩, ⟨2, 9, false⟩, ⟨2, 12, false⟩, ⟨2, 15, false⟩, ⟨3, 0, false⟩,
    ⟨3, 3, false⟩, ⟨4, 6, true⟩, ⟨4, 8, false⟩, ⟨4, 11, false⟩, ⟨4, 14, true⟩, ⟨4, 16, true⟩,
    ⟨5, 0, false⟩, ⟨5, 3, false⟩, ⟨6, 8, false⟩, ⟨6, 11, false⟩, ⟨7, 0, true⟩, ⟨7, 2, false⟩,
    ⟨7, 5, false⟩, ⟨7, 14, true⟩, ⟨7, 16, true⟩, ⟨8, 8, false⟩, ⟨8, 11, false⟩, ⟨9, 2, true⟩,
    ⟨9, 4, true⟩, ⟨9, 6, true⟩, ⟨10, 0, true⟩, ⟨10, 8, false⟩, ⟨10, 11, false⟩, ⟨10, 14, true⟩,
    ⟨10, 16, true⟩, ⟨12, 2, false⟩, ⟨12, 5, false⟩, ⟨12, 8, false⟩, ⟨12, 11, false⟩,
    ⟨13, 0, true⟩, ⟨13, 14, true⟩, ⟨13, 16, true⟩, ⟨14, 2, false⟩, ⟨14, 5, false⟩,
    ⟨14, 8, false⟩, ⟨14, 11, false⟩]

theorem t6_16x18_ok : IsTiling 2 3 16 18 t6_16x18.toFinset ∧ FaultFree 2 3 16 18 t6_16x18.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `16×21` (`2×3` ブロック)。 -/
def t6_16x21 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨0, 18, false⟩, ⟨2, 6, false⟩, ⟨2, 9, false⟩, ⟨2, 12, false⟩, ⟨2, 15, false⟩,
    ⟨2, 18, false⟩, ⟨3, 0, false⟩, ⟨3, 3, false⟩, ⟨4, 6, true⟩, ⟨4, 8, false⟩, ⟨4, 11, false⟩,
    ⟨4, 14, false⟩, ⟨4, 17, true⟩, ⟨4, 19, true⟩, ⟨5, 0, false⟩, ⟨5, 3, false⟩, ⟨6, 8, false⟩,
    ⟨6, 11, false⟩, ⟨6, 14, false⟩, ⟨7, 0, true⟩, ⟨7, 2, false⟩, ⟨7, 5, false⟩, ⟨7, 17, true⟩,
    ⟨7, 19, true⟩, ⟨8, 8, false⟩, ⟨8, 11, false⟩, ⟨8, 14, false⟩, ⟨9, 2, true⟩, ⟨9, 4, true⟩,
    ⟨9, 6, true⟩, ⟨10, 0, true⟩, ⟨10, 8, false⟩, ⟨10, 11, false⟩, ⟨10, 14, false⟩,
    ⟨10, 17, true⟩, ⟨10, 19, true⟩, ⟨12, 2, false⟩, ⟨12, 5, false⟩, ⟨12, 8, false⟩,
    ⟨12, 11, false⟩, ⟨12, 14, false⟩, ⟨13, 0, true⟩, ⟨13, 17, true⟩, ⟨13, 19, true⟩,
    ⟨14, 2, false⟩, ⟨14, 5, false⟩, ⟨14, 8, false⟩, ⟨14, 11, false⟩, ⟨14, 14, false⟩]

theorem t6_16x21_ok : IsTiling 2 3 16 21 t6_16x21.toFinset ∧ FaultFree 2 3 16 21 t6_16x21.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `16×24` (`2×3` ブロック)。 -/
def t6_16x24 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨0, 18, false⟩, ⟨0, 21, false⟩, ⟨2, 6, false⟩, ⟨2, 9, false⟩, ⟨2, 12, false⟩,
    ⟨2, 15, false⟩, ⟨2, 18, false⟩, ⟨2, 21, false⟩, ⟨3, 0, false⟩, ⟨3, 3, false⟩, ⟨4, 6, true⟩,
    ⟨4, 8, false⟩, ⟨4, 11, false⟩, ⟨4, 14, false⟩, ⟨4, 17, false⟩, ⟨4, 20, true⟩, ⟨4, 22, true⟩,
    ⟨5, 0, false⟩, ⟨5, 3, false⟩, ⟨6, 8, false⟩, ⟨6, 11, false⟩, ⟨6, 14, false⟩, ⟨6, 17, false⟩,
    ⟨7, 0, true⟩, ⟨7, 2, false⟩, ⟨7, 5, false⟩, ⟨7, 20, true⟩, ⟨7, 22, true⟩, ⟨8, 8, false⟩,
    ⟨8, 11, false⟩, ⟨8, 14, false⟩, ⟨8, 17, false⟩, ⟨9, 2, true⟩, ⟨9, 4, true⟩, ⟨9, 6, true⟩,
    ⟨10, 0, true⟩, ⟨10, 8, false⟩, ⟨10, 11, false⟩, ⟨10, 14, false⟩, ⟨10, 17, false⟩,
    ⟨10, 20, true⟩, ⟨10, 22, true⟩, ⟨12, 2, false⟩, ⟨12, 5, false⟩, ⟨12, 8, false⟩,
    ⟨12, 11, false⟩, ⟨12, 14, false⟩, ⟨12, 17, false⟩, ⟨13, 0, true⟩, ⟨13, 20, true⟩,
    ⟨13, 22, true⟩, ⟨14, 2, false⟩, ⟨14, 5, false⟩, ⟨14, 8, false⟩, ⟨14, 11, false⟩,
    ⟨14, 14, false⟩, ⟨14, 17, false⟩]

theorem t6_16x24_ok : IsTiling 2 3 16 24 t6_16x24.toFinset ∧ FaultFree 2 3 16 24 t6_16x24.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `16×27` (`2×3` ブロック)。 -/
def t6_16x27 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨0, 18, false⟩, ⟨0, 21, false⟩, ⟨0, 24, false⟩, ⟨2, 6, false⟩, ⟨2, 9, false⟩,
    ⟨2, 12, false⟩, ⟨2, 15, false⟩, ⟨2, 18, false⟩, ⟨2, 21, false⟩, ⟨2, 24, false⟩,
    ⟨3, 0, false⟩, ⟨3, 3, false⟩, ⟨4, 6, true⟩, ⟨4, 8, false⟩, ⟨4, 11, false⟩, ⟨4, 14, false⟩,
    ⟨4, 17, false⟩, ⟨4, 20, false⟩, ⟨4, 23, true⟩, ⟨4, 25, true⟩, ⟨5, 0, false⟩, ⟨5, 3, false⟩,
    ⟨6, 8, false⟩, ⟨6, 11, false⟩, ⟨6, 14, false⟩, ⟨6, 17, false⟩, ⟨6, 20, false⟩, ⟨7, 0, true⟩,
    ⟨7, 2, false⟩, ⟨7, 5, false⟩, ⟨7, 23, true⟩, ⟨7, 25, true⟩, ⟨8, 8, false⟩, ⟨8, 11, false⟩,
    ⟨8, 14, false⟩, ⟨8, 17, false⟩, ⟨8, 20, false⟩, ⟨9, 2, true⟩, ⟨9, 4, true⟩, ⟨9, 6, true⟩,
    ⟨10, 0, true⟩, ⟨10, 8, false⟩, ⟨10, 11, false⟩, ⟨10, 14, false⟩, ⟨10, 17, false⟩,
    ⟨10, 20, false⟩, ⟨10, 23, true⟩, ⟨10, 25, true⟩, ⟨12, 2, false⟩, ⟨12, 5, false⟩,
    ⟨12, 8, false⟩, ⟨12, 11, false⟩, ⟨12, 14, false⟩, ⟨12, 17, false⟩, ⟨12, 20, false⟩,
    ⟨13, 0, true⟩, ⟨13, 23, true⟩, ⟨13, 25, true⟩, ⟨14, 2, false⟩, ⟨14, 5, false⟩,
    ⟨14, 8, false⟩, ⟨14, 11, false⟩, ⟨14, 14, false⟩, ⟨14, 17, false⟩, ⟨14, 20, false⟩]

theorem t6_16x27_ok : IsTiling 2 3 16 27 t6_16x27.toFinset ∧ FaultFree 2 3 16 27 t6_16x27.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `17×18` (`2×3` ブロック)。 -/
def t6_17x18 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨2, 6, false⟩, ⟨2, 9, false⟩, ⟨2, 12, false⟩, ⟨2, 15, false⟩, ⟨3, 0, false⟩,
    ⟨3, 3, false⟩, ⟨4, 6, false⟩, ⟨4, 9, false⟩, ⟨4, 12, false⟩, ⟨4, 15, false⟩, ⟨5, 0, false⟩,
    ⟨5, 3, false⟩, ⟨6, 6, false⟩, ⟨6, 9, false⟩, ⟨6, 12, false⟩, ⟨6, 15, false⟩, ⟨7, 0, false⟩,
    ⟨7, 3, false⟩, ⟨8, 6, true⟩, ⟨8, 8, false⟩, ⟨8, 11, false⟩, ⟨8, 14, true⟩, ⟨8, 16, true⟩,
    ⟨9, 0, false⟩, ⟨9, 3, false⟩, ⟨10, 8, true⟩, ⟨10, 10, true⟩, ⟨10, 12, true⟩, ⟨11, 0, true⟩,
    ⟨11, 2, false⟩, ⟨11, 5, false⟩, ⟨11, 14, true⟩, ⟨11, 16, true⟩, ⟨13, 2, false⟩,
    ⟨13, 5, false⟩, ⟨13, 8, false⟩, ⟨13, 11, false⟩, ⟨14, 0, true⟩, ⟨14, 14, true⟩,
    ⟨14, 16, true⟩, ⟨15, 2, false⟩, ⟨15, 5, false⟩, ⟨15, 8, false⟩, ⟨15, 11, false⟩]

theorem t6_17x18_ok : IsTiling 2 3 17 18 t6_17x18.toFinset ∧ FaultFree 2 3 17 18 t6_17x18.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `17×24` (`2×3` ブロック)。 -/
def t6_17x24 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨0, 18, false⟩, ⟨0, 21, false⟩, ⟨2, 6, false⟩, ⟨2, 9, false⟩, ⟨2, 12, false⟩,
    ⟨2, 15, false⟩, ⟨2, 18, false⟩, ⟨2, 21, false⟩, ⟨3, 0, false⟩, ⟨3, 3, false⟩, ⟨4, 6, false⟩,
    ⟨4, 9, false⟩, ⟨4, 12, false⟩, ⟨4, 15, false⟩, ⟨4, 18, false⟩, ⟨4, 21, false⟩, ⟨5, 0, false⟩,
    ⟨5, 3, false⟩, ⟨6, 6, false⟩, ⟨6, 9, false⟩, ⟨6, 12, false⟩, ⟨6, 15, false⟩, ⟨6, 18, false⟩,
    ⟨6, 21, false⟩, ⟨7, 0, false⟩, ⟨7, 3, false⟩, ⟨8, 6, true⟩, ⟨8, 8, false⟩, ⟨8, 11, false⟩,
    ⟨8, 14, false⟩, ⟨8, 17, false⟩, ⟨8, 20, true⟩, ⟨8, 22, true⟩, ⟨9, 0, false⟩, ⟨9, 3, false⟩,
    ⟨10, 8, true⟩, ⟨10, 10, true⟩, ⟨10, 12, true⟩, ⟨10, 14, true⟩, ⟨10, 16, true⟩,
    ⟨10, 18, true⟩, ⟨11, 0, true⟩, ⟨11, 2, false⟩, ⟨11, 5, false⟩, ⟨11, 20, true⟩,
    ⟨11, 22, true⟩, ⟨13, 2, false⟩, ⟨13, 5, false⟩, ⟨13, 8, false⟩, ⟨13, 11, false⟩,
    ⟨13, 14, false⟩, ⟨13, 17, false⟩, ⟨14, 0, true⟩, ⟨14, 20, true⟩, ⟨14, 22, true⟩,
    ⟨15, 2, false⟩, ⟨15, 5, false⟩, ⟨15, 8, false⟩, ⟨15, 11, false⟩, ⟨15, 14, false⟩,
    ⟨15, 17, false⟩]

theorem t6_17x24_ok : IsTiling 2 3 17 24 t6_17x24.toFinset ∧ FaultFree 2 3 17 24 t6_17x24.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `17×30` (`2×3` ブロック)。 -/
def t6_17x30 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨0, 18, false⟩, ⟨0, 21, false⟩, ⟨0, 24, false⟩, ⟨0, 27, false⟩,
    ⟨2, 6, false⟩, ⟨2, 9, false⟩, ⟨2, 12, false⟩, ⟨2, 15, false⟩, ⟨2, 18, false⟩, ⟨2, 21, false⟩,
    ⟨2, 24, false⟩, ⟨2, 27, false⟩, ⟨3, 0, false⟩, ⟨3, 3, false⟩, ⟨4, 6, false⟩, ⟨4, 9, false⟩,
    ⟨4, 12, false⟩, ⟨4, 15, false⟩, ⟨4, 18, false⟩, ⟨4, 21, false⟩, ⟨4, 24, false⟩,
    ⟨4, 27, false⟩, ⟨5, 0, false⟩, ⟨5, 3, false⟩, ⟨6, 6, false⟩, ⟨6, 9, false⟩, ⟨6, 12, false⟩,
    ⟨6, 15, false⟩, ⟨6, 18, false⟩, ⟨6, 21, false⟩, ⟨6, 24, false⟩, ⟨6, 27, false⟩,
    ⟨7, 0, false⟩, ⟨7, 3, false⟩, ⟨8, 6, true⟩, ⟨8, 8, false⟩, ⟨8, 11, false⟩, ⟨8, 14, false⟩,
    ⟨8, 17, false⟩, ⟨8, 20, false⟩, ⟨8, 23, false⟩, ⟨8, 26, true⟩, ⟨8, 28, true⟩, ⟨9, 0, false⟩,
    ⟨9, 3, false⟩, ⟨10, 8, true⟩, ⟨10, 10, true⟩, ⟨10, 12, true⟩, ⟨10, 14, true⟩, ⟨10, 16, true⟩,
    ⟨10, 18, true⟩, ⟨10, 20, true⟩, ⟨10, 22, true⟩, ⟨10, 24, true⟩, ⟨11, 0, true⟩,
    ⟨11, 2, false⟩, ⟨11, 5, false⟩, ⟨11, 26, true⟩, ⟨11, 28, true⟩, ⟨13, 2, false⟩,
    ⟨13, 5, false⟩, ⟨13, 8, false⟩, ⟨13, 11, false⟩, ⟨13, 14, false⟩, ⟨13, 17, false⟩,
    ⟨13, 20, false⟩, ⟨13, 23, false⟩, ⟨14, 0, true⟩, ⟨14, 26, true⟩, ⟨14, 28, true⟩,
    ⟨15, 2, false⟩, ⟨15, 5, false⟩, ⟨15, 8, false⟩, ⟨15, 11, false⟩, ⟨15, 14, false⟩,
    ⟨15, 17, false⟩, ⟨15, 20, false⟩, ⟨15, 23, false⟩]

theorem t6_17x30_ok : IsTiling 2 3 17 30 t6_17x30.toFinset ∧ FaultFree 2 3 17 30 t6_17x30.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六の `17×36` (`2×3` ブロック)。 -/
def t6_17x36 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩, ⟨0, 12, false⟩,
    ⟨0, 15, false⟩, ⟨0, 18, false⟩, ⟨0, 21, false⟩, ⟨0, 24, false⟩, ⟨0, 27, false⟩,
    ⟨0, 30, false⟩, ⟨0, 33, false⟩, ⟨2, 6, false⟩, ⟨2, 9, false⟩, ⟨2, 12, false⟩, ⟨2, 15, false⟩,
    ⟨2, 18, false⟩, ⟨2, 21, false⟩, ⟨2, 24, false⟩, ⟨2, 27, false⟩, ⟨2, 30, false⟩,
    ⟨2, 33, false⟩, ⟨3, 0, false⟩, ⟨3, 3, false⟩, ⟨4, 6, false⟩, ⟨4, 9, false⟩, ⟨4, 12, false⟩,
    ⟨4, 15, false⟩, ⟨4, 18, false⟩, ⟨4, 21, false⟩, ⟨4, 24, false⟩, ⟨4, 27, false⟩,
    ⟨4, 30, false⟩, ⟨4, 33, false⟩, ⟨5, 0, false⟩, ⟨5, 3, false⟩, ⟨6, 6, false⟩, ⟨6, 9, false⟩,
    ⟨6, 12, false⟩, ⟨6, 15, false⟩, ⟨6, 18, false⟩, ⟨6, 21, false⟩, ⟨6, 24, false⟩,
    ⟨6, 27, false⟩, ⟨6, 30, false⟩, ⟨6, 33, false⟩, ⟨7, 0, false⟩, ⟨7, 3, false⟩, ⟨8, 6, true⟩,
    ⟨8, 8, false⟩, ⟨8, 11, false⟩, ⟨8, 14, false⟩, ⟨8, 17, false⟩, ⟨8, 20, false⟩,
    ⟨8, 23, false⟩, ⟨8, 26, false⟩, ⟨8, 29, false⟩, ⟨8, 32, true⟩, ⟨8, 34, true⟩, ⟨9, 0, false⟩,
    ⟨9, 3, false⟩, ⟨10, 8, true⟩, ⟨10, 10, true⟩, ⟨10, 12, true⟩, ⟨10, 14, true⟩, ⟨10, 16, true⟩,
    ⟨10, 18, true⟩, ⟨10, 20, true⟩, ⟨10, 22, true⟩, ⟨10, 24, true⟩, ⟨10, 26, true⟩,
    ⟨10, 28, true⟩, ⟨10, 30, true⟩, ⟨11, 0, true⟩, ⟨11, 2, false⟩, ⟨11, 5, false⟩,
    ⟨11, 32, true⟩, ⟨11, 34, true⟩, ⟨13, 2, false⟩, ⟨13, 5, false⟩, ⟨13, 8, false⟩,
    ⟨13, 11, false⟩, ⟨13, 14, false⟩, ⟨13, 17, false⟩, ⟨13, 20, false⟩, ⟨13, 23, false⟩,
    ⟨13, 26, false⟩, ⟨13, 29, false⟩, ⟨14, 0, true⟩, ⟨14, 32, true⟩, ⟨14, 34, true⟩,
    ⟨15, 2, false⟩, ⟨15, 5, false⟩, ⟨15, 8, false⟩, ⟨15, 11, false⟩, ⟨15, 14, false⟩,
    ⟨15, 17, false⟩, ⟨15, 20, false⟩, ⟨15, 23, false⟩, ⟨15, 26, false⟩, ⟨15, 29, false⟩]

theorem t6_17x36_ok : IsTiling 2 3 17 36 t6_17x36.toFinset ∧ FaultFree 2 3 17 36 t6_17x36.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 表六に描かれた敷き詰めの一覧 (縦, 横, 配置)。全部で 27 個。 -/
def table6 : List (ℕ × ℕ × List Brick) :=
  [(11, 18, t6_11x18), (11, 24, t6_11x24), (11, 30, t6_11x30), (11, 36, t6_11x36),
    (13, 18, t6_13x18), (13, 24, t6_13x24), (13, 30, t6_13x30), (13, 36, t6_13x36),
    (14, 15, t6_14x15), (14, 18, t6_14x18), (14, 21, t6_14x21), (14, 24, t6_14x24),
    (14, 27, t6_14x27), (15, 14, t6_15x14), (15, 16, t6_15x16), (15, 18, t6_15x18),
    (15, 20, t6_15x20), (15, 22, t6_15x22), (16, 15, t6_16x15), (16, 18, t6_16x18),
    (16, 21, t6_16x21), (16, 24, t6_16x24), (16, 27, t6_16x27), (17, 18, t6_17x18),
    (17, 24, t6_17x24), (17, 30, t6_17x30), (17, 36, t6_17x36)]

/-- 表六の敷き詰めは、どれも `2×3` ブロックによる貫通線のない長方形である。 -/
theorem table6_ok : ∀ e ∈ table6, IsTiling 2 3 e.1 e.2.1 e.2.2.toFinset ∧ FaultFree 2 3 e.1 e.2.1 e.2.2.toFinset := by
  have h : (table6.all fun e => checkTiling 2 3 e.1 e.2.1 e.2.2 && checkFF 2 3 e.1 e.2.1 e.2.2) = true := by
    decide +kernel
  intro e he
  have h' := List.all_eq_true.mp h e he
  rw [Bool.and_eq_true] at h'
  exact check_sound (by decide) (by decide) h'.1 h'.2

theorem table6_length : table6.length = 27 := by decide

/-- 表六に載っている大きさ。 -/
theorem table6_sizes : table6.map (fun e => (e.1, e.2.1)) =
  [(11, 18), (11, 24), (11, 30), (11, 36), (13, 18), (13, 24), (13, 30), (13, 36), (14, 15),
    (14, 18), (14, 21), (14, 24), (14, 27), (15, 14), (15, 16), (15, 18), (15, 20), (15, 22),
    (16, 15), (16, 18), (16, 21), (16, 24), (16, 27), (17, 18), (17, 24), (17, 30), (17, 36)] := by
  decide +kernel

/-- 図三十八・図三十九 (`a = 4`, `b = 9`): `(ab+a+b) × 3ab = 49×108`。 -/
def fig39 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 4, true⟩, ⟨0, 8, true⟩, ⟨0, 12, true⟩, ⟨0, 16, true⟩, ⟨0, 20, true⟩,
    ⟨0, 24, true⟩, ⟨0, 28, true⟩, ⟨0, 32, true⟩, ⟨0, 36, false⟩, ⟨0, 45, false⟩, ⟨0, 54, false⟩,
    ⟨0, 63, false⟩, ⟨0, 72, false⟩, ⟨0, 81, false⟩, ⟨0, 90, false⟩, ⟨0, 99, false⟩,
    ⟨4, 36, true⟩, ⟨4, 40, false⟩, ⟨4, 49, false⟩, ⟨4, 58, false⟩, ⟨4, 67, false⟩, ⟨4, 76, true⟩,
    ⟨4, 80, true⟩, ⟨4, 84, true⟩, ⟨4, 88, true⟩, ⟨4, 92, true⟩, ⟨4, 96, true⟩, ⟨4, 100, true⟩,
    ⟨4, 104, true⟩, ⟨8, 40, true⟩, ⟨8, 44, true⟩, ⟨8, 48, true⟩, ⟨8, 52, true⟩, ⟨8, 56, true⟩,
    ⟨8, 60, true⟩, ⟨8, 64, true⟩, ⟨8, 68, true⟩, ⟨8, 72, true⟩, ⟨9, 0, false⟩, ⟨9, 9, false⟩,
    ⟨9, 18, false⟩, ⟨9, 27, false⟩, ⟨13, 0, true⟩, ⟨13, 4, false⟩, ⟨13, 13, false⟩,
    ⟨13, 22, false⟩, ⟨13, 31, false⟩, ⟨13, 76, true⟩, ⟨13, 80, true⟩, ⟨13, 84, true⟩,
    ⟨13, 88, true⟩, ⟨13, 92, true⟩, ⟨13, 96, true⟩, ⟨13, 100, true⟩, ⟨13, 104, true⟩,
    ⟨17, 4, false⟩, ⟨17, 13, false⟩, ⟨17, 22, false⟩, ⟨17, 31, false⟩, ⟨17, 40, false⟩,
    ⟨17, 49, false⟩, ⟨17, 58, false⟩, ⟨17, 67, false⟩, ⟨21, 4, false⟩, ⟨21, 13, false⟩,
    ⟨21, 22, false⟩, ⟨21, 31, false⟩, ⟨21, 40, false⟩, ⟨21, 49, false⟩, ⟨21, 58, false⟩,
    ⟨21, 67, false⟩, ⟨22, 0, true⟩, ⟨22, 76, true⟩, ⟨22, 80, true⟩, ⟨22, 84, true⟩,
    ⟨22, 88, true⟩, ⟨22, 92, true⟩, ⟨22, 96, true⟩, ⟨22, 100, true⟩, ⟨22, 104, true⟩,
    ⟨25, 4, false⟩, ⟨25, 13, false⟩, ⟨25, 22, false⟩, ⟨25, 31, false⟩, ⟨25, 40, false⟩,
    ⟨25, 49, false⟩, ⟨25, 58, false⟩, ⟨25, 67, false⟩, ⟨29, 4, false⟩, ⟨29, 13, false⟩,
    ⟨29, 22, false⟩, ⟨29, 31, false⟩, ⟨29, 40, false⟩, ⟨29, 49, false⟩, ⟨29, 58, false⟩,
    ⟨29, 67, false⟩, ⟨31, 0, true⟩, ⟨31, 76, true⟩, ⟨31, 80, true⟩, ⟨31, 84, true⟩,
    ⟨31, 88, true⟩, ⟨31, 92, true⟩, ⟨31, 96, true⟩, ⟨31, 100, true⟩, ⟨31, 104, true⟩,
    ⟨33, 4, false⟩, ⟨33, 13, false⟩, ⟨33, 22, false⟩, ⟨33, 31, false⟩, ⟨33, 40, false⟩,
    ⟨33, 49, false⟩, ⟨33, 58, false⟩, ⟨33, 67, false⟩, ⟨37, 4, false⟩, ⟨37, 13, false⟩,
    ⟨37, 22, false⟩, ⟨37, 31, false⟩, ⟨37, 40, false⟩, ⟨37, 49, false⟩, ⟨37, 58, false⟩,
    ⟨37, 67, false⟩, ⟨40, 0, true⟩, ⟨40, 76, true⟩, ⟨40, 80, true⟩, ⟨40, 84, true⟩,
    ⟨40, 88, true⟩, ⟨40, 92, true⟩, ⟨40, 96, true⟩, ⟨40, 100, true⟩, ⟨40, 104, true⟩,
    ⟨41, 4, false⟩, ⟨41, 13, false⟩, ⟨41, 22, false⟩, ⟨41, 31, false⟩, ⟨41, 40, false⟩,
    ⟨41, 49, false⟩, ⟨41, 58, false⟩, ⟨41, 67, false⟩, ⟨45, 4, false⟩, ⟨45, 13, false⟩,
    ⟨45, 22, false⟩, ⟨45, 31, false⟩, ⟨45, 40, false⟩, ⟨45, 49, false⟩, ⟨45, 58, false⟩,
    ⟨45, 67, false⟩]

theorem fig39_ok : IsTiling 4 9 49 108 fig39.toFinset ∧ FaultFree 4 9 49 108 fig39.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 図四十・図四十一 (`a = 4`, `b = 9`): `(2ab+a) × (2ab+b) = 76×81`。 -/
def fig41 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 4, true⟩, ⟨0, 8, true⟩, ⟨0, 12, true⟩, ⟨0, 16, true⟩, ⟨0, 20, true⟩,
    ⟨0, 24, true⟩, ⟨0, 28, true⟩, ⟨0, 32, true⟩, ⟨0, 36, false⟩, ⟨0, 45, false⟩, ⟨0, 54, false⟩,
    ⟨0, 63, false⟩, ⟨0, 72, false⟩, ⟨4, 36, true⟩, ⟨4, 40, false⟩, ⟨4, 49, true⟩, ⟨4, 53, true⟩,
    ⟨4, 57, true⟩, ⟨4, 61, true⟩, ⟨4, 65, true⟩, ⟨4, 69, true⟩, ⟨4, 73, true⟩, ⟨4, 77, true⟩,
    ⟨8, 40, false⟩, ⟨9, 0, false⟩, ⟨9, 9, false⟩, ⟨9, 18, false⟩, ⟨9, 27, false⟩,
    ⟨12, 40, false⟩, ⟨13, 0, true⟩, ⟨13, 4, false⟩, ⟨13, 13, false⟩, ⟨13, 22, false⟩,
    ⟨13, 31, false⟩, ⟨13, 49, true⟩, ⟨13, 53, true⟩, ⟨13, 57, true⟩, ⟨13, 61, true⟩,
    ⟨13, 65, true⟩, ⟨13, 69, true⟩, ⟨13, 73, true⟩, ⟨13, 77, true⟩, ⟨16, 40, false⟩,
    ⟨17, 4, true⟩, ⟨17, 8, true⟩, ⟨17, 12, true⟩, ⟨17, 16, true⟩, ⟨17, 20, true⟩, ⟨17, 24, true⟩,
    ⟨17, 28, true⟩, ⟨17, 32, true⟩, ⟨17, 36, true⟩, ⟨20, 40, false⟩, ⟨22, 0, true⟩,
    ⟨22, 49, true⟩, ⟨22, 53, true⟩, ⟨22, 57, true⟩, ⟨22, 61, true⟩, ⟨22, 65, true⟩,
    ⟨22, 69, true⟩, ⟨22, 73, true⟩, ⟨22, 77, true⟩, ⟨24, 40, false⟩, ⟨26, 4, true⟩,
    ⟨26, 8, true⟩, ⟨26, 12, true⟩, ⟨26, 16, true⟩, ⟨26, 20, true⟩, ⟨26, 24, true⟩,
    ⟨26, 28, true⟩, ⟨26, 32, true⟩, ⟨26, 36, true⟩, ⟨28, 40, false⟩, ⟨31, 0, true⟩,
    ⟨31, 49, true⟩, ⟨31, 53, true⟩, ⟨31, 57, true⟩, ⟨31, 61, true⟩, ⟨31, 65, true⟩,
    ⟨31, 69, true⟩, ⟨31, 73, true⟩, ⟨31, 77, true⟩, ⟨32, 40, false⟩, ⟨35, 4, true⟩,
    ⟨35, 8, true⟩, ⟨35, 12, true⟩, ⟨35, 16, true⟩, ⟨35, 20, true⟩, ⟨35, 24, true⟩,
    ⟨35, 28, true⟩, ⟨35, 32, true⟩, ⟨35, 36, true⟩, ⟨36, 40, false⟩, ⟨40, 0, true⟩,
    ⟨40, 40, false⟩, ⟨40, 49, true⟩, ⟨40, 53, true⟩, ⟨40, 57, true⟩, ⟨40, 61, true⟩,
    ⟨40, 65, true⟩, ⟨40, 69, true⟩, ⟨40, 73, true⟩, ⟨40, 77, true⟩, ⟨44, 4, false⟩,
    ⟨44, 13, false⟩, ⟨44, 22, false⟩, ⟨44, 31, false⟩, ⟨44, 40, false⟩, ⟨48, 4, false⟩,
    ⟨48, 13, false⟩, ⟨48, 22, false⟩, ⟨48, 31, false⟩, ⟨48, 40, false⟩, ⟨49, 0, true⟩,
    ⟨49, 49, true⟩, ⟨49, 53, true⟩, ⟨49, 57, true⟩, ⟨49, 61, true⟩, ⟨49, 65, true⟩,
    ⟨49, 69, true⟩, ⟨49, 73, true⟩, ⟨49, 77, true⟩, ⟨52, 4, false⟩, ⟨52, 13, false⟩,
    ⟨52, 22, false⟩, ⟨52, 31, false⟩, ⟨52, 40, false⟩, ⟨56, 4, false⟩, ⟨56, 13, false⟩,
    ⟨56, 22, false⟩, ⟨56, 31, false⟩, ⟨56, 40, false⟩, ⟨58, 0, true⟩, ⟨58, 49, true⟩,
    ⟨58, 53, true⟩, ⟨58, 57, true⟩, ⟨58, 61, true⟩, ⟨58, 65, true⟩, ⟨58, 69, true⟩,
    ⟨58, 73, true⟩, ⟨58, 77, true⟩, ⟨60, 4, false⟩, ⟨60, 13, false⟩, ⟨60, 22, false⟩,
    ⟨60, 31, false⟩, ⟨60, 40, false⟩, ⟨64, 4, false⟩, ⟨64, 13, false⟩, ⟨64, 22, false⟩,
    ⟨64, 31, false⟩, ⟨64, 40, false⟩, ⟨67, 0, true⟩, ⟨67, 49, true⟩, ⟨67, 53, true⟩,
    ⟨67, 57, true⟩, ⟨67, 61, true⟩, ⟨67, 65, true⟩, ⟨67, 69, true⟩, ⟨67, 73, true⟩,
    ⟨67, 77, true⟩, ⟨68, 4, false⟩, ⟨68, 13, false⟩, ⟨68, 22, false⟩, ⟨68, 31, false⟩,
    ⟨68, 40, false⟩, ⟨72, 4, false⟩, ⟨72, 13, false⟩, ⟨72, 22, false⟩, ⟨72, 31, false⟩,
    ⟨72, 40, false⟩]

theorem fig41_ok : IsTiling 4 9 76 81 fig41.toFinset ∧ FaultFree 4 9 76 81 fig41.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 図四十二の下の図 (`a = 4`, `b = 9`): 図三十八を横に `ab` 広げた `49×144`。 -/
def fig42 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 4, true⟩, ⟨0, 8, true⟩, ⟨0, 12, true⟩, ⟨0, 16, true⟩, ⟨0, 20, true⟩,
    ⟨0, 24, true⟩, ⟨0, 28, true⟩, ⟨0, 32, true⟩, ⟨0, 36, false⟩, ⟨0, 45, false⟩, ⟨0, 54, false⟩,
    ⟨0, 63, false⟩, ⟨0, 72, false⟩, ⟨0, 81, false⟩, ⟨0, 90, false⟩, ⟨0, 99, false⟩,
    ⟨0, 108, false⟩, ⟨0, 117, false⟩, ⟨0, 126, false⟩, ⟨0, 135, false⟩, ⟨4, 36, true⟩,
    ⟨4, 40, false⟩, ⟨4, 49, false⟩, ⟨4, 58, false⟩, ⟨4, 67, false⟩, ⟨4, 76, false⟩,
    ⟨4, 85, false⟩, ⟨4, 94, false⟩, ⟨4, 103, false⟩, ⟨4, 112, true⟩, ⟨4, 116, true⟩,
    ⟨4, 120, true⟩, ⟨4, 124, true⟩, ⟨4, 128, true⟩, ⟨4, 132, true⟩, ⟨4, 136, true⟩,
    ⟨4, 140, true⟩, ⟨8, 40, true⟩, ⟨8, 44, true⟩, ⟨8, 48, true⟩, ⟨8, 52, true⟩, ⟨8, 56, true⟩,
    ⟨8, 60, true⟩, ⟨8, 64, true⟩, ⟨8, 68, true⟩, ⟨8, 72, true⟩, ⟨8, 76, true⟩, ⟨8, 80, true⟩,
    ⟨8, 84, true⟩, ⟨8, 88, true⟩, ⟨8, 92, true⟩, ⟨8, 96, true⟩, ⟨8, 100, true⟩, ⟨8, 104, true⟩,
    ⟨8, 108, true⟩, ⟨9, 0, false⟩, ⟨9, 9, false⟩, ⟨9, 18, false⟩, ⟨9, 27, false⟩, ⟨13, 0, true⟩,
    ⟨13, 4, false⟩, ⟨13, 13, false⟩, ⟨13, 22, false⟩, ⟨13, 31, false⟩, ⟨13, 112, true⟩,
    ⟨13, 116, true⟩, ⟨13, 120, true⟩, ⟨13, 124, true⟩, ⟨13, 128, true⟩, ⟨13, 132, true⟩,
    ⟨13, 136, true⟩, ⟨13, 140, true⟩, ⟨17, 4, false⟩, ⟨17, 13, false⟩, ⟨17, 22, false⟩,
    ⟨17, 31, false⟩, ⟨17, 40, false⟩, ⟨17, 49, false⟩, ⟨17, 58, false⟩, ⟨17, 67, false⟩,
    ⟨17, 76, false⟩, ⟨17, 85, false⟩, ⟨17, 94, false⟩, ⟨17, 103, false⟩, ⟨21, 4, false⟩,
    ⟨21, 13, false⟩, ⟨21, 22, false⟩, ⟨21, 31, false⟩, ⟨21, 40, false⟩, ⟨21, 49, false⟩,
    ⟨21, 58, false⟩, ⟨21, 67, false⟩, ⟨21, 76, false⟩, ⟨21, 85, false⟩, ⟨21, 94, false⟩,
    ⟨21, 103, false⟩, ⟨22, 0, true⟩, ⟨22, 112, true⟩, ⟨22, 116, true⟩, ⟨22, 120, true⟩,
    ⟨22, 124, true⟩, ⟨22, 128, true⟩, ⟨22, 132, true⟩, ⟨22, 136, true⟩, ⟨22, 140, true⟩,
    ⟨25, 4, false⟩, ⟨25, 13, false⟩, ⟨25, 22, false⟩, ⟨25, 31, false⟩, ⟨25, 40, false⟩,
    ⟨25, 49, false⟩, ⟨25, 58, false⟩, ⟨25, 67, false⟩, ⟨25, 76, false⟩, ⟨25, 85, false⟩,
    ⟨25, 94, false⟩, ⟨25, 103, false⟩, ⟨29, 4, false⟩, ⟨29, 13, false⟩, ⟨29, 22, false⟩,
    ⟨29, 31, false⟩, ⟨29, 40, false⟩, ⟨29, 49, false⟩, ⟨29, 58, false⟩, ⟨29, 67, false⟩,
    ⟨29, 76, false⟩, ⟨29, 85, false⟩, ⟨29, 94, false⟩, ⟨29, 103, false⟩, ⟨31, 0, true⟩,
    ⟨31, 112, true⟩, ⟨31, 116, true⟩, ⟨31, 120, true⟩, ⟨31, 124, true⟩, ⟨31, 128, true⟩,
    ⟨31, 132, true⟩, ⟨31, 136, true⟩, ⟨31, 140, true⟩, ⟨33, 4, false⟩, ⟨33, 13, false⟩,
    ⟨33, 22, false⟩, ⟨33, 31, false⟩, ⟨33, 40, false⟩, ⟨33, 49, false⟩, ⟨33, 58, false⟩,
    ⟨33, 67, false⟩, ⟨33, 76, false⟩, ⟨33, 85, false⟩, ⟨33, 94, false⟩, ⟨33, 103, false⟩,
    ⟨37, 4, false⟩, ⟨37, 13, false⟩, ⟨37, 22, false⟩, ⟨37, 31, false⟩, ⟨37, 40, false⟩,
    ⟨37, 49, false⟩, ⟨37, 58, false⟩, ⟨37, 67, false⟩, ⟨37, 76, false⟩, ⟨37, 85, false⟩,
    ⟨37, 94, false⟩, ⟨37, 103, false⟩, ⟨40, 0, true⟩, ⟨40, 112, true⟩, ⟨40, 116, true⟩,
    ⟨40, 120, true⟩, ⟨40, 124, true⟩, ⟨40, 128, true⟩, ⟨40, 132, true⟩, ⟨40, 136, true⟩,
    ⟨40, 140, true⟩, ⟨41, 4, false⟩, ⟨41, 13, false⟩, ⟨41, 22, false⟩, ⟨41, 31, false⟩,
    ⟨41, 40, false⟩, ⟨41, 49, false⟩, ⟨41, 58, false⟩, ⟨41, 67, false⟩, ⟨41, 76, false⟩,
    ⟨41, 85, false⟩, ⟨41, 94, false⟩, ⟨41, 103, false⟩, ⟨45, 4, false⟩, ⟨45, 13, false⟩,
    ⟨45, 22, false⟩, ⟨45, 31, false⟩, ⟨45, 40, false⟩, ⟨45, 49, false⟩, ⟨45, 58, false⟩,
    ⟨45, 67, false⟩, ⟨45, 76, false⟩, ⟨45, 85, false⟩, ⟨45, 94, false⟩, ⟨45, 103, false⟩]

theorem fig42_ok : IsTiling 4 9 49 144 fig42.toFinset ∧ FaultFree 4 9 49 144 fig42.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 図四十三の下の図 (`a = 4`, `b = 9`): 図三十八を縦に `a + b` 広げた `62×108`。 -/
def fig43 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 4, true⟩, ⟨0, 8, true⟩, ⟨0, 12, true⟩, ⟨0, 16, true⟩, ⟨0, 20, true⟩,
    ⟨0, 24, true⟩, ⟨0, 28, true⟩, ⟨0, 32, true⟩, ⟨0, 36, false⟩, ⟨0, 45, false⟩, ⟨0, 54, false⟩,
    ⟨0, 63, false⟩, ⟨0, 72, false⟩, ⟨0, 81, false⟩, ⟨0, 90, false⟩, ⟨0, 99, false⟩,
    ⟨4, 36, false⟩, ⟨4, 45, false⟩, ⟨4, 54, false⟩, ⟨4, 63, false⟩, ⟨4, 72, false⟩,
    ⟨4, 81, false⟩, ⟨4, 90, false⟩, ⟨4, 99, false⟩, ⟨8, 36, true⟩, ⟨8, 40, true⟩, ⟨8, 44, true⟩,
    ⟨8, 48, true⟩, ⟨8, 52, true⟩, ⟨8, 56, true⟩, ⟨8, 60, true⟩, ⟨8, 64, true⟩, ⟨8, 68, true⟩,
    ⟨8, 72, true⟩, ⟨8, 76, true⟩, ⟨8, 80, true⟩, ⟨8, 84, true⟩, ⟨8, 88, true⟩, ⟨8, 92, true⟩,
    ⟨8, 96, true⟩, ⟨8, 100, true⟩, ⟨8, 104, true⟩, ⟨9, 0, false⟩, ⟨9, 9, false⟩, ⟨9, 18, false⟩,
    ⟨9, 27, false⟩, ⟨13, 0, true⟩, ⟨13, 4, true⟩, ⟨13, 8, true⟩, ⟨13, 12, true⟩, ⟨13, 16, true⟩,
    ⟨13, 20, true⟩, ⟨13, 24, true⟩, ⟨13, 28, true⟩, ⟨13, 32, true⟩, ⟨17, 36, true⟩,
    ⟨17, 40, false⟩, ⟨17, 49, false⟩, ⟨17, 58, false⟩, ⟨17, 67, false⟩, ⟨17, 76, true⟩,
    ⟨17, 80, true⟩, ⟨17, 84, true⟩, ⟨17, 88, true⟩, ⟨17, 92, true⟩, ⟨17, 96, true⟩,
    ⟨17, 100, true⟩, ⟨17, 104, true⟩, ⟨21, 40, true⟩, ⟨21, 44, true⟩, ⟨21, 48, true⟩,
    ⟨21, 52, true⟩, ⟨21, 56, true⟩, ⟨21, 60, true⟩, ⟨21, 64, true⟩, ⟨21, 68, true⟩,
    ⟨21, 72, true⟩, ⟨22, 0, false⟩, ⟨22, 9, false⟩, ⟨22, 18, false⟩, ⟨22, 27, false⟩,
    ⟨26, 0, true⟩, ⟨26, 4, false⟩, ⟨26, 13, false⟩, ⟨26, 22, false⟩, ⟨26, 31, false⟩,
    ⟨26, 76, true⟩, ⟨26, 80, true⟩, ⟨26, 84, true⟩, ⟨26, 88, true⟩, ⟨26, 92, true⟩,
    ⟨26, 96, true⟩, ⟨26, 100, true⟩, ⟨26, 104, true⟩, ⟨30, 4, false⟩, ⟨30, 13, false⟩,
    ⟨30, 22, false⟩, ⟨30, 31, false⟩, ⟨30, 40, false⟩, ⟨30, 49, false⟩, ⟨30, 58, false⟩,
    ⟨30, 67, false⟩, ⟨34, 4, false⟩, ⟨34, 13, false⟩, ⟨34, 22, false⟩, ⟨34, 31, false⟩,
    ⟨34, 40, false⟩, ⟨34, 49, false⟩, ⟨34, 58, false⟩, ⟨34, 67, false⟩, ⟨35, 0, true⟩,
    ⟨35, 76, true⟩, ⟨35, 80, true⟩, ⟨35, 84, true⟩, ⟨35, 88, true⟩, ⟨35, 92, true⟩,
    ⟨35, 96, true⟩, ⟨35, 100, true⟩, ⟨35, 104, true⟩, ⟨38, 4, false⟩, ⟨38, 13, false⟩,
    ⟨38, 22, false⟩, ⟨38, 31, false⟩, ⟨38, 40, false⟩, ⟨38, 49, false⟩, ⟨38, 58, false⟩,
    ⟨38, 67, false⟩, ⟨42, 4, false⟩, ⟨42, 13, false⟩, ⟨42, 22, false⟩, ⟨42, 31, false⟩,
    ⟨42, 40, false⟩, ⟨42, 49, false⟩, ⟨42, 58, false⟩, ⟨42, 67, false⟩, ⟨44, 0, true⟩,
    ⟨44, 76, true⟩, ⟨44, 80, true⟩, ⟨44, 84, true⟩, ⟨44, 88, true⟩, ⟨44, 92, true⟩,
    ⟨44, 96, true⟩, ⟨44, 100, true⟩, ⟨44, 104, true⟩, ⟨46, 4, false⟩, ⟨46, 13, false⟩,
    ⟨46, 22, false⟩, ⟨46, 31, false⟩, ⟨46, 40, false⟩, ⟨46, 49, false⟩, ⟨46, 58, false⟩,
    ⟨46, 67, false⟩, ⟨50, 4, false⟩, ⟨50, 13, false⟩, ⟨50, 22, false⟩, ⟨50, 31, false⟩,
    ⟨50, 40, false⟩, ⟨50, 49, false⟩, ⟨50, 58, false⟩, ⟨50, 67, false⟩, ⟨53, 0, true⟩,
    ⟨53, 76, true⟩, ⟨53, 80, true⟩, ⟨53, 84, true⟩, ⟨53, 88, true⟩, ⟨53, 92, true⟩,
    ⟨53, 96, true⟩, ⟨53, 100, true⟩, ⟨53, 104, true⟩, ⟨54, 4, false⟩, ⟨54, 13, false⟩,
    ⟨54, 22, false⟩, ⟨54, 31, false⟩, ⟨54, 40, false⟩, ⟨54, 49, false⟩, ⟨54, 58, false⟩,
    ⟨54, 67, false⟩, ⟨58, 4, false⟩, ⟨58, 13, false⟩, ⟨58, 22, false⟩, ⟨58, 31, false⟩,
    ⟨58, 40, false⟩, ⟨58, 49, false⟩, ⟨58, 58, false⟩, ⟨58, 67, false⟩]

theorem fig43_ok : IsTiling 4 9 62 108 fig43.toFinset ∧ FaultFree 4 9 62 108 fig43.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 図四十四の右の図 (`a = 4`, `b = 9`): 図四十を横に `b` 広げた `76×90`。 -/
def fig44 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 4, true⟩, ⟨0, 8, true⟩, ⟨0, 12, true⟩, ⟨0, 16, true⟩, ⟨0, 20, true⟩,
    ⟨0, 24, true⟩, ⟨0, 28, true⟩, ⟨0, 32, true⟩, ⟨0, 36, false⟩, ⟨0, 45, false⟩, ⟨0, 54, false⟩,
    ⟨0, 63, false⟩, ⟨0, 72, false⟩, ⟨0, 81, false⟩, ⟨4, 36, true⟩, ⟨4, 40, false⟩,
    ⟨4, 49, false⟩, ⟨4, 58, true⟩, ⟨4, 62, true⟩, ⟨4, 66, true⟩, ⟨4, 70, true⟩, ⟨4, 74, true⟩,
    ⟨4, 78, true⟩, ⟨4, 82, true⟩, ⟨4, 86, true⟩, ⟨8, 40, false⟩, ⟨8, 49, false⟩, ⟨9, 0, false⟩,
    ⟨9, 9, false⟩, ⟨9, 18, false⟩, ⟨9, 27, false⟩, ⟨12, 40, false⟩, ⟨12, 49, false⟩,
    ⟨13, 0, true⟩, ⟨13, 4, false⟩, ⟨13, 13, false⟩, ⟨13, 22, false⟩, ⟨13, 31, false⟩,
    ⟨13, 58, true⟩, ⟨13, 62, true⟩, ⟨13, 66, true⟩, ⟨13, 70, true⟩, ⟨13, 74, true⟩,
    ⟨13, 78, true⟩, ⟨13, 82, true⟩, ⟨13, 86, true⟩, ⟨16, 40, false⟩, ⟨16, 49, false⟩,
    ⟨17, 4, true⟩, ⟨17, 8, true⟩, ⟨17, 12, true⟩, ⟨17, 16, true⟩, ⟨17, 20, true⟩, ⟨17, 24, true⟩,
    ⟨17, 28, true⟩, ⟨17, 32, true⟩, ⟨17, 36, true⟩, ⟨20, 40, false⟩, ⟨20, 49, false⟩,
    ⟨22, 0, true⟩, ⟨22, 58, true⟩, ⟨22, 62, true⟩, ⟨22, 66, true⟩, ⟨22, 70, true⟩,
    ⟨22, 74, true⟩, ⟨22, 78, true⟩, ⟨22, 82, true⟩, ⟨22, 86, true⟩, ⟨24, 40, false⟩,
    ⟨24, 49, false⟩, ⟨26, 4, true⟩, ⟨26, 8, true⟩, ⟨26, 12, true⟩, ⟨26, 16, true⟩,
    ⟨26, 20, true⟩, ⟨26, 24, true⟩, ⟨26, 28, true⟩, ⟨26, 32, true⟩, ⟨26, 36, true⟩,
    ⟨28, 40, false⟩, ⟨28, 49, false⟩, ⟨31, 0, true⟩, ⟨31, 58, true⟩, ⟨31, 62, true⟩,
    ⟨31, 66, true⟩, ⟨31, 70, true⟩, ⟨31, 74, true⟩, ⟨31, 78, true⟩, ⟨31, 82, true⟩,
    ⟨31, 86, true⟩, ⟨32, 40, false⟩, ⟨32, 49, false⟩, ⟨35, 4, true⟩, ⟨35, 8, true⟩,
    ⟨35, 12, true⟩, ⟨35, 16, true⟩, ⟨35, 20, true⟩, ⟨35, 24, true⟩, ⟨35, 28, true⟩,
    ⟨35, 32, true⟩, ⟨35, 36, true⟩, ⟨36, 40, false⟩, ⟨36, 49, false⟩, ⟨40, 0, true⟩,
    ⟨40, 40, false⟩, ⟨40, 49, false⟩, ⟨40, 58, true⟩, ⟨40, 62, true⟩, ⟨40, 66, true⟩,
    ⟨40, 70, true⟩, ⟨40, 74, true⟩, ⟨40, 78, true⟩, ⟨40, 82, true⟩, ⟨40, 86, true⟩,
    ⟨44, 4, false⟩, ⟨44, 13, false⟩, ⟨44, 22, false⟩, ⟨44, 31, false⟩, ⟨44, 40, false⟩,
    ⟨44, 49, false⟩, ⟨48, 4, false⟩, ⟨48, 13, false⟩, ⟨48, 22, false⟩, ⟨48, 31, false⟩,
    ⟨48, 40, false⟩, ⟨48, 49, false⟩, ⟨49, 0, true⟩, ⟨49, 58, true⟩, ⟨49, 62, true⟩,
    ⟨49, 66, true⟩, ⟨49, 70, true⟩, ⟨49, 74, true⟩, ⟨49, 78, true⟩, ⟨49, 82, true⟩,
    ⟨49, 86, true⟩, ⟨52, 4, false⟩, ⟨52, 13, false⟩, ⟨52, 22, false⟩, ⟨52, 31, false⟩,
    ⟨52, 40, false⟩, ⟨52, 49, false⟩, ⟨56, 4, false⟩, ⟨56, 13, false⟩, ⟨56, 22, false⟩,
    ⟨56, 31, false⟩, ⟨56, 40, false⟩, ⟨56, 49, false⟩, ⟨58, 0, true⟩, ⟨58, 58, true⟩,
    ⟨58, 62, true⟩, ⟨58, 66, true⟩, ⟨58, 70, true⟩, ⟨58, 74, true⟩, ⟨58, 78, true⟩,
    ⟨58, 82, true⟩, ⟨58, 86, true⟩, ⟨60, 4, false⟩, ⟨60, 13, false⟩, ⟨60, 22, false⟩,
    ⟨60, 31, false⟩, ⟨60, 40, false⟩, ⟨60, 49, false⟩, ⟨64, 4, false⟩, ⟨64, 13, false⟩,
    ⟨64, 22, false⟩, ⟨64, 31, false⟩, ⟨64, 40, false⟩, ⟨64, 49, false⟩, ⟨67, 0, true⟩,
    ⟨67, 58, true⟩, ⟨67, 62, true⟩, ⟨67, 66, true⟩, ⟨67, 70, true⟩, ⟨67, 74, true⟩,
    ⟨67, 78, true⟩, ⟨67, 82, true⟩, ⟨67, 86, true⟩, ⟨68, 4, false⟩, ⟨68, 13, false⟩,
    ⟨68, 22, false⟩, ⟨68, 31, false⟩, ⟨68, 40, false⟩, ⟨68, 49, false⟩, ⟨72, 4, false⟩,
    ⟨72, 13, false⟩, ⟨72, 22, false⟩, ⟨72, 31, false⟩, ⟨72, 40, false⟩, ⟨72, 49, false⟩]

theorem fig44_ok : IsTiling 4 9 76 90 fig44.toFinset ∧ FaultFree 4 9 76 90 fig44.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 図四十五の右の図 (`a = 4`, `b = 9`): 図四十を縦に `a` 広げた `80×81`。 -/
def fig45 : List Brick :=
  [⟨0, 0, true⟩, ⟨0, 4, true⟩, ⟨0, 8, true⟩, ⟨0, 12, true⟩, ⟨0, 16, true⟩, ⟨0, 20, true⟩,
    ⟨0, 24, true⟩, ⟨0, 28, true⟩, ⟨0, 32, true⟩, ⟨0, 36, false⟩, ⟨0, 45, false⟩, ⟨0, 54, false⟩,
    ⟨0, 63, false⟩, ⟨0, 72, false⟩, ⟨4, 36, false⟩, ⟨4, 45, false⟩, ⟨4, 54, false⟩,
    ⟨4, 63, false⟩, ⟨4, 72, false⟩, ⟨8, 36, true⟩, ⟨8, 40, false⟩, ⟨8, 49, true⟩, ⟨8, 53, true⟩,
    ⟨8, 57, true⟩, ⟨8, 61, true⟩, ⟨8, 65, true⟩, ⟨8, 69, true⟩, ⟨8, 73, true⟩, ⟨8, 77, true⟩,
    ⟨9, 0, false⟩, ⟨9, 9, false⟩, ⟨9, 18, false⟩, ⟨9, 27, false⟩, ⟨12, 40, false⟩,
    ⟨13, 0, false⟩, ⟨13, 9, false⟩, ⟨13, 18, false⟩, ⟨13, 27, false⟩, ⟨16, 40, false⟩,
    ⟨17, 0, true⟩, ⟨17, 4, false⟩, ⟨17, 13, false⟩, ⟨17, 22, false⟩, ⟨17, 31, false⟩,
    ⟨17, 49, true⟩, ⟨17, 53, true⟩, ⟨17, 57, true⟩, ⟨17, 61, true⟩, ⟨17, 65, true⟩,
    ⟨17, 69, true⟩, ⟨17, 73, true⟩, ⟨17, 77, true⟩, ⟨20, 40, false⟩, ⟨21, 4, true⟩,
    ⟨21, 8, true⟩, ⟨21, 12, true⟩, ⟨21, 16, true⟩, ⟨21, 20, true⟩, ⟨21, 24, true⟩,
    ⟨21, 28, true⟩, ⟨21, 32, true⟩, ⟨21, 36, true⟩, ⟨24, 40, false⟩, ⟨26, 0, true⟩,
    ⟨26, 49, true⟩, ⟨26, 53, true⟩, ⟨26, 57, true⟩, ⟨26, 61, true⟩, ⟨26, 65, true⟩,
    ⟨26, 69, true⟩, ⟨26, 73, true⟩, ⟨26, 77, true⟩, ⟨28, 40, false⟩, ⟨30, 4, true⟩,
    ⟨30, 8, true⟩, ⟨30, 12, true⟩, ⟨30, 16, true⟩, ⟨30, 20, true⟩, ⟨30, 24, true⟩,
    ⟨30, 28, true⟩, ⟨30, 32, true⟩, ⟨30, 36, true⟩, ⟨32, 40, false⟩, ⟨35, 0, true⟩,
    ⟨35, 49, true⟩, ⟨35, 53, true⟩, ⟨35, 57, true⟩, ⟨35, 61, true⟩, ⟨35, 65, true⟩,
    ⟨35, 69, true⟩, ⟨35, 73, true⟩, ⟨35, 77, true⟩, ⟨36, 40, false⟩, ⟨39, 4, true⟩,
    ⟨39, 8, true⟩, ⟨39, 12, true⟩, ⟨39, 16, true⟩, ⟨39, 20, true⟩, ⟨39, 24, true⟩,
    ⟨39, 28, true⟩, ⟨39, 32, true⟩, ⟨39, 36, true⟩, ⟨40, 40, false⟩, ⟨44, 0, true⟩,
    ⟨44, 40, false⟩, ⟨44, 49, true⟩, ⟨44, 53, true⟩, ⟨44, 57, true⟩, ⟨44, 61, true⟩,
    ⟨44, 65, true⟩, ⟨44, 69, true⟩, ⟨44, 73, true⟩, ⟨44, 77, true⟩, ⟨48, 4, false⟩,
    ⟨48, 13, false⟩, ⟨48, 22, false⟩, ⟨48, 31, false⟩, ⟨48, 40, false⟩, ⟨52, 4, false⟩,
    ⟨52, 13, false⟩, ⟨52, 22, false⟩, ⟨52, 31, false⟩, ⟨52, 40, false⟩, ⟨53, 0, true⟩,
    ⟨53, 49, true⟩, ⟨53, 53, true⟩, ⟨53, 57, true⟩, ⟨53, 61, true⟩, ⟨53, 65, true⟩,
    ⟨53, 69, true⟩, ⟨53, 73, true⟩, ⟨53, 77, true⟩, ⟨56, 4, false⟩, ⟨56, 13, false⟩,
    ⟨56, 22, false⟩, ⟨56, 31, false⟩, ⟨56, 40, false⟩, ⟨60, 4, false⟩, ⟨60, 13, false⟩,
    ⟨60, 22, false⟩, ⟨60, 31, false⟩, ⟨60, 40, false⟩, ⟨62, 0, true⟩, ⟨62, 49, true⟩,
    ⟨62, 53, true⟩, ⟨62, 57, true⟩, ⟨62, 61, true⟩, ⟨62, 65, true⟩, ⟨62, 69, true⟩,
    ⟨62, 73, true⟩, ⟨62, 77, true⟩, ⟨64, 4, false⟩, ⟨64, 13, false⟩, ⟨64, 22, false⟩,
    ⟨64, 31, false⟩, ⟨64, 40, false⟩, ⟨68, 4, false⟩, ⟨68, 13, false⟩, ⟨68, 22, false⟩,
    ⟨68, 31, false⟩, ⟨68, 40, false⟩, ⟨71, 0, true⟩, ⟨71, 49, true⟩, ⟨71, 53, true⟩,
    ⟨71, 57, true⟩, ⟨71, 61, true⟩, ⟨71, 65, true⟩, ⟨71, 69, true⟩, ⟨71, 73, true⟩,
    ⟨71, 77, true⟩, ⟨72, 4, false⟩, ⟨72, 13, false⟩, ⟨72, 22, false⟩, ⟨72, 31, false⟩,
    ⟨72, 40, false⟩, ⟨76, 4, false⟩, ⟨76, 13, false⟩, ⟨76, 22, false⟩, ⟨76, 31, false⟩,
    ⟨76, 40, false⟩]

theorem fig45_ok : IsTiling 4 9 80 81 fig45.toFinset ∧ FaultFree 4 9 80 81 fig45.toFinset :=
  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end Twsf
