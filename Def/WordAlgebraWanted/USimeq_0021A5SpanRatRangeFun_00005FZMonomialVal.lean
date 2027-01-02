module
public import Theorem.NumberTheory.MultipleZeta.HZeroBasis.Part2
@[expose] public section
open MetaMathlibExt.MultipleZeta in


def MathlibExt.NumberTheory.MultipleZeta.WordAlgebraWanted.spanEquivHZero :
    ↥(Submodule.span ℚ (Set.range (fun idx : HZeroIndex => zMonomial idx.val))) ≃ₗ[ℚ]
      ↥hZero where
  toFun x := ⟨x.val, (Subalgebra.mem_toSubmodule hZero).mp (hZero_span_eq ▸ x.property)⟩
  invFun x := ⟨x.val, hZero_span_eq.symm ▸ (Subalgebra.mem_toSubmodule hZero).mpr x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
