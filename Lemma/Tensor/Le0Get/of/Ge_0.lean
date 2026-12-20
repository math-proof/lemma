import Lemma.Tensor.EqGet0_0
import Lemma.Tensor.LeGetS.of.Le
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Le0Get.of.Ge_0)
- [fin](?lemma=Tensor.Le0Get.of.Ge_0.fin)
-/
@[path, fin]
private lemma main
  [LE α]
  [Zero α]
  {A : Tensor α s}
-- given
  (h : A ≥ 0)
  (i : Fin A.length) :
-- imply
  A[i] ≥ 0 := by
-- proof
  let i₀ : Fin (0 : Tensor α s).length := Fin.cast (Length (0 : Tensor α s) A).symm i
  have := LeGetS.of.Le h i₀
  have hle : 0 ≤ A[i₀]'(GtLength i₀ A) := by
    rw [← EqGet0_0 i₀]
    grind
  simpa [i₀, Fin.cast] using hle

@[path]
private lemma ndarray
  [LE α]
  [Zero α]
  {A : NDArray α s}
-- given
  (h : A ≥ 0)
  (i : Fin A.length) :
-- imply
  A[i] ≥ 0 := by
-- proof
  let i₀ : Fin (0 : NDArray α s).length := Fin.cast (Length.ndarray (0 : NDArray α s) A).symm i
  have := LeGetS.of.Le.ndarray h i₀
  have hle : 0 ≤ A[i₀]'(GtLength.ndarray i₀ A) := by
    rw [← EqGet0_0.ndarray i₀]
    grind
  simpa [i₀, Fin.cast] using hle


-- created on 2026-07-28
-- updated on 2026-12-20
