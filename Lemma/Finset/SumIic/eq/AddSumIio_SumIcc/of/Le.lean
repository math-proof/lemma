import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Initialize.Tactic.Attr.Basic


/-- A block can compute its inclusive prefixes locally and add the total before the block. -/
@[path]
private lemma main
  [AddCommMonoid M]
  {n : ℕ}
  {k i : Fin n}
-- given
  (h : k ≤ i)
  (f : Fin n → M) :
-- imply
  (∑ j ∈ Finset.Iic i, f[j]) =
    (∑ j ∈ Finset.Iio k, f[j]) + ∑ j ∈ Finset.Icc k i, f[j] := by
-- proof
  have he : Finset.Iic i = Finset.Iio k ∪ Finset.Icc k i := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Iio, Finset.mem_Icc]
    if hj : j < k then
      simp [hj, (hj.trans_le h).le]
    else
      simp [hj, le_of_not_gt hj]
  rw [he, Finset.sum_union]
  apply Finset.disjoint_left.mpr
  intro j hj hk
  apply (Finset.mem_Iio.mp hj).not_ge (Finset.mem_Icc.mp hk).1


-- created on 2026-12-25
