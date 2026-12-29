import Instance.HAppend.Tensor_Append_Cons.Tensor_Append_Cons.Tensor_Append_ConsAdd
import Lemma.Bool.SEq.is.EqCast.of.Eq
open Bool Fin Int List Nat


/--
attribute generated:
- [path](?lemma=Tensor.DataAppend.as.FlattenMap₂_CastS_SplitAtData)
- [cast](?lemma=Tensor.DataAppend.eq.Cast_FlattenMap₂_CastS_SplitAtData)
-/
@[path, cast]
private lemma main
  {b_z : List ℕ}
-- given
  (A : Tensor α (b_z ++ m :: s))
  (B : Tensor α (b_z ++ n :: s)) :
-- imply
  let a : List.Vector (List.Vector α (m * s.prod)) b_z.prod := cast (by simp) (A.data.splitAt b_z.length)
  let b : List.Vector (List.Vector α (n * s.prod)) b_z.prod := cast (by simp) (B.data.splitAt b_z.length)
  (A ++ B).data ≃ (List.Vector.map₂ HAppend.hAppend a b).flatten := by
-- proof
  apply SEq.of.Eq_Cast.Eq
  .
    simp [HAppend.hAppend]
  .
    grind

@[path, cast]
private lemma ndarray
  {b_z : List ℕ}
-- given
  (A : NDArray α (b_z ++ m :: s))
  (B : NDArray α (b_z ++ n :: s)) :
-- imply
  let a : Fin b_z.prod → Fin (m * s.prod) → α := cast (by simp) (Function.splitAt A.data b_z.length)
  let b : Fin b_z.prod → Fin (n * s.prod) → α := cast (by simp) (Function.splitAt B.data b_z.length)
  SEq (Vector := fun k => Fin k → α) (A ++ B).data (Function.flatten (Function.map₂ a HAppend.hAppend b)) := by
-- proof
  intro a b
  refine ⟨?_, ?_⟩
  ·
    simp [List.prod_append, List.prod_cons, Nat.add_mul]
  ·
    have h_rows : (m + n) * s.prod = m * s.prod + n * s.prod :=
      Nat.add_mul m n s.prod
    have h_cast {p q : ℕ} (h : p = q) (v : Fin p → α) :
      cast (congrArg (fun k => Fin k → α) h) v ≍ v := by
      cases h
      rfl
    have h_cast_apply {p q : ℕ} (h : p = q) (f : Fin p → α) (j : Fin q) :
      cast (congrArg (fun k => Fin k → α) h) f j = f (Fin.cast h.symm j) := by
      subst h
      rfl
    let N := b_z.prod * ((m + n) * s.prod)
    have hL : (b_z ++ (m + n) :: s).prod = N := by
      simp [N, List.prod_append, List.prod_cons]
    have hR : b_z.prod * (m * s.prod + n * s.prod) = N := by
      simp [N, h_rows]
    let lhs : Fin N → α := cast (congrArg (fun k => Fin k → α) hL) (A ++ B).data
    let rhs : Fin N → α :=
      cast (congrArg (fun k => Fin k → α) hR)
        (Function.flatten (Function.map₂ a HAppend.hAppend b))
    apply (h_cast hL (A ++ B).data).symm.trans
    apply HEq.trans _ (h_cast hR _)
    apply heq_of_eq
    funext k
    have hcastL := h_cast_apply hL (A ++ B).data k
    have hcastR := h_cast_apply hR
      (Function.flatten (Function.map₂ a HAppend.hAppend b)) k
    change lhs k = rhs k
    simp only [lhs, rhs]
    rw [hcastL, hcastR]
    simp only [HAppend.hAppend, Function.flatten, Function.map₂, a, b]
    rw [h_cast_apply]
    simp only [Function.flatten]
    rw [h_cast_apply]
    have hdiv : k.val / ((m + n) * s.prod) = k.val / (m * s.prod + n * s.prod) := by
      rw [h_rows]
    have hmod : k.val % ((m + n) * s.prod) = k.val % (m * s.prod + n * s.prod) := by
      rw [h_rows]
    simp [Fin.cast, finProdFinEquiv]
    ·
      have hkR : k.val < b_z.prod * (m * s.prod + n * s.prod) :=
        Nat.lt_of_lt_of_eq k.isLt hR.symm
      let kR' : Fin (b_z.prod * (m * s.prod + n * s.prod)) := ⟨k.val, hkR⟩
      have hA : a k.divNat = a kR'.divNat := by
        congr 1
        apply Fin.ext
        simp [Fin.divNat, kR', hdiv]
      have hB : b k.divNat = b kR'.divNat := by
        congr 1
        apply Fin.ext
        simp [Fin.divNat, kR', hdiv]
      change (a k.divNat ++ b k.divNat) _ = (a _ ++ b _) _
      rw [hA, hB]
      simp [HAppend.hAppend, Fin.append, Fin.addCases]
      if hlt : k.val % ((m + n) * s.prod) < m * s.prod then
        have hlt' : k.val % (m * s.prod + n * s.prod) < m * s.prod := by
          rwa [← hmod]
        simp [hlt, hlt']
        congr 1
        apply Fin.ext
        simp [Fin.modNat, hmod]
      else
        have hlt' : ¬ k.val % (m * s.prod + n * s.prod) < m * s.prod := by
          rwa [← hmod]
        simp [hlt, hlt']
        congr 1
        apply Fin.ext
        simp [Fin.modNat, hmod]
    ·
      exact h_rows.symm
    ·
      exact hL.symm


-- created on 2026-04-25
-- updated on 2026-12-28
