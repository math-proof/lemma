import Lemma.Tensor.GetGetSlice.eq.Get.of.Lt_Min
open Tensor List


/--
attribute generated:
- [path](?lemma=Tensor.GetGetSlice.eq.Get)
- [fin](?lemma=Tensor.GetGetSlice.eq.Get.fin)
- [comm](?lemma=Tensor.Get.eq.GetGetSlice)
- [fin.comm](?lemma=Tensor.Get.eq.GetGetSlice.fin)
-/
@[path, fin, comm, fin.comm]
private lemma main
  {X : Tensor α s}
  {n : ℕ}
-- given
  (i : Fin ((⟨0, n, 1⟩ : Slice).length X.length)) :
-- imply
  have : i < n ⊓ X.length := by simp [← LengthSlice.eq.Min]
  X[:n].get i = X[i]'(by aesop) := by
-- proof
  match s with
  | [] =>
    intro h
    simp [Tensor.length] at h
  | s₀ :: s =>
    intro h
    simp only [Tensor.length] at h
    apply GetGetSlice.eq.Get.of.Lt_Min X h

@[path]
private lemma ndarray
  {X : NDArray α s}
  {n : ℕ}
-- given
  (i : Fin ((⟨0, n, 1⟩ : Slice).length X.length)) :
-- imply
  have : i < n ⊓ X.length := by simp [← LengthSlice.eq.Min]
  X[:n].get i = X[i]'(by aesop) := by
-- proof
  match s with
  | [] =>
    intro h
    simp [NDArray.length] at h
  | s₀ :: s =>
    intro h
    simp only [NDArray.length] at h
    apply GetGetSlice.eq.Get.of.Lt_Min.ndarray X h


-- created on 2025-08-05
-- updated on 2026-12-13
