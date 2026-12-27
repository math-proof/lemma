-- Carved from Lemma/Definitions/Def_GroupCohomology_GaloisSUnits.lean: instance decls only.
module

public import Mathlib
public import Def.GroupCohomology_GaloisSUnits
@[expose] public section

set_option autoImplicit false

noncomputable section


namespace groupCohomology

open ValuationSubring

variable (S : Finset Nat.Primes)

instance instMulDistribMulActionGaloisSUnits :
    MulDistribMulAction (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ↥(galoisSUnits S) where
  smul σ x := ⟨σ • (x : (AlgebraicClosure ℚ)ˣ), by
    intro A hA
    obtain ⟨h₁, h₂⟩ := x.2 (A.comap (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ))
      (fun q hq h => hA q hq ((A.liesOverPrime_comap_algEquiv_iff σ q).1 h))
    refine ⟨h₁, ?_⟩
    rw [← smul_inv']
    exact h₂⟩
  one_smul x := Subtype.ext (one_smul _ (x : (AlgebraicClosure ℚ)ˣ))
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ (x : (AlgebraicClosure ℚ)ˣ))
  smul_mul σ x y := Subtype.ext (smul_mul' σ (x : (AlgebraicClosure ℚ)ˣ) (y : (AlgebraicClosure ℚ)ˣ))
  smul_one σ := Subtype.ext (smul_one σ)

end groupCohomology

end
