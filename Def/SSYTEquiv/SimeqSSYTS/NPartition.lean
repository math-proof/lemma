module
public import Theorem.Combinatorics.Young.SSYTEquiv.Part3
@[expose] public section


/-- The equivalence between the two SSYT types. -/
def SSYTEquiv.ssytEquiv {N : ℕ} [NeZero N] (μ : SymmetricFunctions.NPartition N) :
    SymmetricFunctions.SSYT μ ≃ SSYT (sfNPartition_to_SchurBasics μ) := {
  toFun := toSchurBasicsSSYT,
  invFun := toSFSSYT,
  left_inv := toSFSSYT_toSchurBasicsSSYT,
  right_inv := toSchurBasicsSSYT_toSFSSYT,
  }
