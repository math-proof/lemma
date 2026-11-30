import Lemma.Fin.Any_Eq_AddMul.of.Lt_Mul
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
open Vector Fin


/--
attribute generated:
- [path](?lemma=Vector.Any_And_EqGetFlatten.of.Lt_Mul)
- [fin](?lemma=Vector.Any_And_EqGetFlatten.of.Lt_Mul)
- [val](?lemma=Vector.Any_And_EqGetFlatten.of.Lt_Mul)
-/
@[path, fin, val]
private lemma main
-- given
  (h : t < m * n)
  (v : List.Vector (List.Vector α n) m) :
-- imply
  ∃ (i : Fin m) (j : Fin n), t = i * n + j ∧ v.flatten[t] = v[i, j] := by
-- proof
  let ⟨q, r, h⟩ := Any_Eq_AddMul.of.Lt_Mul h
  use q, r
  constructor
  .
    exact h
  .
    apply GetFlatten.eq.Get.of.Eq_AddMul h

/-- The function view of `Any_And_EqGetFlatten`: every flattened entry is a matrix entry. -/
@[path, Fun, val]
private lemma Fun
-- given
  (h : t < m * n)
  (v : Fin m → Fin n → α) :
-- imply
  ∃ (i : Fin m) (j : Fin n), t = i * n + j ∧ v.flatten[t] = v[i][j] := by
-- proof
  let ⟨q, r, hqr⟩ := Any_Eq_AddMul.of.Lt_Mul h
  refine ⟨q, r, hqr, ?_⟩
  subst hqr
  have h1 : (⟨↑q * n + ↑r, by grind⟩ : Fin (m * n)) = finProdFinEquiv (q, r) := by
    apply Fin.ext
    show ↑q * n + ↑r = ↑r + n * ↑q
    rw [Nat.mul_comm ↑q n, Nat.add_comm]
  rw [getElem_fin_apply, h1]
  simp [Function.flatten]


-- created on 2025-11-02
-- updated on 2026-11-30
