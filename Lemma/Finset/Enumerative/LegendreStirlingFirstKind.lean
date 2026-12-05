module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.LegendreStirlingFirstKind
open MetaMathlibExt


/--
[legendreStirlingFirst_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/LegendreStirlingFirstKind.lean)
-/
@[path]
private lemma main
  {k : ℕ} :
-- imply
  legendreStirlingFirst 0 k = if k = 0 then 1 else 0 := by
-- proof
  simpa [legendreStirlingFirst] using
    jacobiStirlingFirst_initial_row (R := ℤ) (k := k) (ζ := (1 : ℤ))

/--
[legendreStirlingFirst_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/LegendreStirlingFirstKind.lean)
-/
@[path]
private lemma succ_aux
  {n k : ℕ} :
-- imply
  legendreStirlingFirst (n + 1) (k + 1) =
    legendreStirlingFirst n k -
    (n : ℤ) * ((n + 1 : ℕ) : ℤ) * legendreStirlingFirst n (k + 1) := by
-- proof
  simpa [legendreStirlingFirst, Nat.cast_add, Nat.cast_one] using
    jacobiStirlingFirst_recurrence (R := ℤ) (n := n) (k := k) (ζ := (1 : ℤ))

/--
[legendreStirlingFirst_eq_zero_of_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/LegendreStirlingFirstKind.lean)
-/
@[path]
private lemma eq_zero_of_lt_aux
  {n k : ℕ}
-- given
  (h : n < k) :
-- imply
  legendreStirlingFirst n k = 0 := by
-- proof
  simpa [legendreStirlingFirst] using
    jacobiStirlingFirst_support (R := ℤ) (n := n) (k := k) (ζ := (1 : ℤ)) h

/--
[legendreStirlingFirst_diag](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/LegendreStirlingFirstKind.lean)
-/
@[path]
private lemma diag_aux
-- given
  (n : ℕ) :
-- imply
  legendreStirlingFirst n n = 1 := by
-- proof
  simpa [legendreStirlingFirst] using
    jacobiStirlingFirst_diagonal (R := ℤ) (n := n) (ζ := (1 : ℤ))


-- created on 2026-10-20
-- updated on 2026-12-05
