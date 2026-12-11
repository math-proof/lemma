import Lemma.Vector.GetSum.eq.Sum_Get
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Instance.HEqual.FunctionFin.FunctionFin
open Vector


@[path]
private lemma main
  [AddCommMonoid α]
  [DecidableEq ι]
-- given
  (h : n = n')
  (s : Finset ι)
  (x : ι → List.Vector α n) :
-- imply
  ∑ i ∈ s, x i ≃ ∑ i ∈ s, cast (congrArg (List.Vector α) h) (x i) := by
-- proof
  apply SEq.of.All_EqGetS.Eq h
  intro i
  rw [GetSum.eq.Sum_Get]
  have h_i := i.isLt
  simp [h] at h_i
  let x' : ι → List.Vector α n' := fun j => cast (congrArg (List.Vector α) h) (x j)
  have := GetSum.eq.Sum_Get s x' ⟨i, h_i⟩
  aesop

@[path]
private lemma Fun
  [AddCommMonoid α]
  [DecidableEq ι]
-- given
  (h : n = n')
  (s : Finset ι)
  (x : ι → Fin n → α) :
-- imply
  ∑ i ∈ s, x i ＝
    (∑ i ∈ s, cast (congrArg (fun n => Fin n → α) h) (x i)) := by
-- proof
  apply SEq.of.All_EqGetS.Eq.fun h
  intro k
  cases h
  simp [GetSum.eq.Sum_Get.fun]


-- created on 2025-11-06
-- updated on 2026-12-05
