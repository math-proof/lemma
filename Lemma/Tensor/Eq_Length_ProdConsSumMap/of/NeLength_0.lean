import Def.Data.Tensor.Shape
import Lemma.List.LengthFlatten.eq.SumMap_FunLength
open List Nat


@[path]
private lemma main
  {s : List (Tensor α shape)}
-- given
  (h : s.length ≠ 0) :
-- imply
  let head_dimension := shape.headD 1 * s.length
  let tail_dimension := s[0].shape.tail
  (head_dimension :: tail_dimension).prod = ((s.map fun X => X.data.val).flatten).length := by
-- proof
  intro head_dimension tail_dimension
  let data := (s.map fun X => X.data.val).flatten
  have h : data.length = ((s.map fun X => X.data.val).map fun X => X.length).sum :=
    LengthFlatten.eq.SumMap_FunLength
  have h_eq_prod := ProdCons.eq.Mul_Prod head_dimension tail_dimension
  rw [h, h_eq_prod]
  simp
  have h_Eq_Fun : ((fun X => X.length) ∘ fun X : Tensor α shape => X.data.val) = fun X => X.data.val.length := by
    congr
  simp [h_Eq_Fun]
  simp [head_dimension]
  rw [mul_comm (b := s.length)]
  rw [MulMul.eq.Mul_Mul]
  have h_tail_dimension : tail_dimension = shape.tail := by
    simp [tail_dimension]
    simp [Tensor.shape]
  have h_Eq : shape.head?.getD 1 * tail_dimension.prod = shape.prod := by
    rw [h_tail_dimension]
    cases shape <;> simp_all
  rw [h_Eq]

@[path]
private lemma ndarray
  {s : List (NDArray α shape)}
-- given
  (h : s.length ≠ 0) :
-- imply
  let head_dimension := shape.headD 1 * s.length
  let tail_dimension := shape.tail
  (head_dimension :: tail_dimension).prod = ((s.map fun X => List.ofFn X.data).flatten).length := by
-- proof
  intro head_dimension tail_dimension
  let data := (s.map fun X => List.ofFn X.data).flatten
  have h : data.length = ((s.map fun X => List.ofFn X.data).map fun X => X.length).sum :=
    LengthFlatten.eq.SumMap_FunLength
  have h_eq_prod := ProdCons.eq.Mul_Prod head_dimension tail_dimension
  rw [h, h_eq_prod]
  simp
  have h_Eq_Fun : ((fun X => X.length) ∘ fun X : NDArray α shape => List.ofFn X.data) = fun _ => shape.prod := by
    funext X
    simp [List.length_ofFn]
  simp [h_Eq_Fun]
  simp [head_dimension]
  rw [mul_comm (b := s.length)]
  rw [MulMul.eq.Mul_Mul]
  have h_tail_dimension : tail_dimension = shape.tail := by
    simp [tail_dimension]
  have h_Eq : shape.head?.getD 1 * tail_dimension.prod = shape.prod := by
    rw [h_tail_dimension]
    cases shape <;> simp_all
  rw [h_Eq]


-- created on 2024-07-01
-- updated on 2026-12-05
