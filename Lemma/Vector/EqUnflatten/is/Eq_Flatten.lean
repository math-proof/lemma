import Lemma.Vector.EqUnflattenFlatten
open Vector


/--
attribute generated:
- [path](?lemma=Vector.EqUnflatten.is.Eq_Flatten)
- [comm](?lemma=Vector.Eq_Flatten.is.EqUnflatten)
- [mp](?lemma=Vector.Eq_Flatten.of.EqUnflatten)
- [mpr](?lemma=Vector.EqUnflatten.of.Eq_Flatten)
- [mp.comm](?lemma=Vector.EqFlatten.of.Eq_Unflatten)
- [mpr.comm](?lemma=Vector.Eq_Unflatten.of.EqFlatten)
- [comm.is](?lemma=Vector.Eq_Unflatten.is.EqFlatten)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma main
-- given
  (v : List.Vector α (m * n))
  (u : List.Vector (List.Vector α n) m) :
-- imply
  v.unflatten = u ↔ v = u.flatten := by
-- proof
  constructor <;>
    intro h
  ·
    rw [← h]
    rw [EqFlattenUnflatten]
  ·
    rw [h]
    rw [EqUnflattenFlatten]

/-- The function view of `Eq_Flatten`: `unflatten v = u` iff `v = flatten u`. -/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma Fun
-- given
  (v : Fin (m * n) → α)
  (u : Fin m → Fin n → α) :
-- imply
  v.unflatten = u ↔ v = u.flatten := by
-- proof
  constructor <;> intro h
  ·
    funext i
    rw [Function.flatten]
    have h' := congrFun (congrFun h (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
    rw [Function.unflatten] at h'
    have h_inv : finProdFinEquiv ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2) = i :=
      Equiv.apply_symm_apply _ _
    rwa [h_inv] at h'
  ·
    rw [h]
    funext i j
    rw [Function.unflatten]
    simp only [Function.flatten]
    rw [Equiv.symm_apply_apply]


-- created on 2025-11-14
-- updated on 2026-12-09
