module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Set.In.is.Any_Eq_Get
public import Lemma.Nat.Eq.Eq.UFn
public import Lemma.List.LengthGetProduct.eq.Length.of.GtLengthProduct
open Set List Bool Nat


@[path]
private lemma main
  {x s : List ℕ}
-- given
  (h : x ∈ s.cartesianProduct) :
-- imply
  x.length = s.length := by
-- proof
  unfold List.cartesianProduct at h
  let ⟨i, h⟩ := Any_Eq_Get.of.In h
  have h := Eq.Eq.UFn h List.length
  rw [h]
  have hi := i.isLt
  have := LengthGetProduct.eq.Length.of.GtLengthProduct hi
  simp at this
  rw [← this]
  simp_all


-- created on 2025-06-14
-- updated on 2026-12-15
