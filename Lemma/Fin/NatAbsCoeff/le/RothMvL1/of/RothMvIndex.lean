module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {m : ℕ}
  (P : MvPolynomial (Fin m) ℤ) (i : RothMvIndex m) :
-- imply
  (P.coeff i).natAbs ≤ rothMvL1 P := by
-- proof
  classical
  unfold rothMvL1 rothFinsuppL1
  if ha : P.coeff i = 0 then
    simp [ha]
  else
    exact Finset.single_le_sum (fun b _ ↦ Nat.zero_le (P.coeff b).natAbs)
      (Finsupp.mem_support_iff.mpr ha)


-- created on 2026-10-21
-- updated on 2026-11-29
