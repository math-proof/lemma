import Lemma.Tensor.GetDot.eq.DotGet.of.GtLengthS
open List Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetDot.as.DotGet.of.LtLengthS.ou.EqLength_1.Ne_Nil)
- [fin](?lemma=Tensor.GetDot.as.DotGet.of.LtLengthS.ou.EqLength_1.Ne_Nil.fin)
-/
@[path, fin]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : s ≠ [])
  (h_len : s'.length < s.length ∨ s'.length = 1)
  (X : Tensor α (n :: s))
  (Y : Tensor α (n' :: s'))
  (i : Fin n) :
-- imply
  have h_len : s'.length ≤ s.length := by
    obtain h_len | h_len := h_len
    ·
      omega
    ·
      simp_all
      apply GeLength_1.of.Ne_Nil h_s
  (X ⬝ᵥ Y)[i]'(GtLengthDot.of.LeLengthS.Ne_Nil h_s h_len X Y i) ≃ X[i] ⬝ᵥ Y := by
-- proof
  obtain h_len | h_len := h_len
  ·
    apply GetDot.eq.DotGet.of.GtLengthS h_len
  ·
    match s' with
    | [k'] =>
      apply GetDot.eq.DotGet.of.Ne_Nil h_s

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : s ≠ [])
  (h_len : s'.length < s.length ∨ s'.length = 1)
  (X : NDArray α (n :: s))
  (Y : NDArray α (n' :: s'))
  (i : Fin n) :
-- imply
  have h_len : s'.length ≤ s.length := by
    obtain h_len | h_len := h_len
    ·
      omega
    ·
      simp_all
      apply GeLength_1.of.Ne_Nil h_s
  (X ⬝ᵥ Y)[i]'(GtLengthDot.of.LeLengthS.Ne_Nil.ndarray h_s h_len X Y i) ≃ X[i] ⬝ᵥ Y := by
-- proof
  obtain h_len | h_len := h_len
  ·
    apply GetDot.eq.DotGet.of.GtLengthS.ndarray h_len
  ·
    match s' with
    | [k'] =>
      apply GetDot.eq.DotGet.of.Ne_Nil.ndarray h_s


-- created on 2026-01-04
-- updated on 2026-12-30
