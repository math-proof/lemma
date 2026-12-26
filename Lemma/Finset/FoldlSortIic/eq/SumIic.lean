import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Initialize.Tactic.Attr.Basic


/-- Starting at zero and adding contributions in index order computes the inclusive prefix. -/
@[path]
private lemma main
  [AddCommMonoid M]
  {n : ℕ}
-- given
  (f : Fin n → M)
  (i : Fin n) :
-- imply
  ((Finset.Iic i).sort (· ≤ ·)).foldl (fun s j => s + f[j]) 0 =
    ∑ j ∈ Finset.Iic i, f[j] := by
-- proof
  simpa only [Finset.sort_toFinset, List.sum_eq_foldl, List.foldl_map] using
    (List.sum_toFinset (fun j => f[j]) ((Finset.Iic i).sort_nodup (· ≤ ·))).symm


-- created on 2026-12-25
