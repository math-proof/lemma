module
public import Def.LinearAlgebra.Matrix.Determinant.CauchyBinet.Part4
public import Def.CauchyBinet.PermBrace.PreservesPrefix.Nat.PermFin
@[expose] public section


namespace AlgebraicCombinatorics.CauchyBinet

/-- Equivalence between Fin k and the subtype {i : Fin n // i.val < k}. -/
noncomputable def finEquivSubtypeLt (n k : ℕ) (hk : k ≤ n) : 
    Fin k ≃ {i : Fin n // ltPred n k i} := by
  refine ⟨fun j => ⟨⟨j.val, by omega⟩, j.isLt⟩, 
         fun x => ⟨x.val.val, x.prop⟩, ?_, ?_⟩
  · intro j; rfl
  · intro x; rfl

/-- Equivalence between Fin (n-k) and the subtype {i : Fin n // ¬(i.val < k)}. -/
noncomputable def finEquivSubtypeGe (n k : ℕ) (hk : k ≤ n) : 
    Fin (n - k) ≃ {i : Fin n // ¬ltPred n k i} := by
  refine ⟨fun j => ⟨⟨j.val + k, ?_⟩, ?_⟩, 
         fun x => ⟨x.val.val - k, ?_⟩, ?_, ?_⟩
  · have hj := j.isLt; omega
  · have hj := j.isLt; simp only [ltPred, not_lt]; omega
  · have hx := x.prop
    have hxlt := x.val.isLt
    simp only [ltPred] at hx
    push Not at hx
    omega
  · intro j
    simp only [Fin.ext_iff]
    have hj := j.isLt
    have : j.val + k - k = j.val := Nat.add_sub_cancel j.val k
    exact this
  · intro x
    simp only [Subtype.ext_iff, Fin.ext_iff]
    have hx := x.prop
    simp only [ltPred] at hx
    push Not at hx
    have : x.val.val - k + k = x.val.val := Nat.sub_add_cancel hx
    exact this

end AlgebraicCombinatorics.CauchyBinet
