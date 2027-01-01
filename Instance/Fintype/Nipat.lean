module
public import Mathlib
public import Def.LinearAlgebra.Matrix.Determinant.LGV2.Part29
public import Def.Combinatorics.Young.OmegaInvolution.Part2
public import Def.Combinatorics.Enumerative.Partition.NPartition.Part9
public import Def.Combinatorics.Young.LittlewoodRichardson.Part17
public import Lemma.Matrix.LGV2
public import Lemma.Nat.NPartition
public import Def.Combinatorics.Young.PieriJacobiTrudi.Part28
open Finset BigOperators Matrix MvPolynomial


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Combinatorics/Young/PieriJacobiTrudi.lean -/
namespace SymmetricFunctions

variable {N : ℕ} {R : Type*} [CommRing R]

/-- Fintype instance for Nipat via the equivalence with SkewSSYT. -/
noncomputable instance Nipat.fintype (lam mu : Fin N → ℕ)
    (hlam : ∀ i j : Fin N, i ≤ j → lam j ≤ lam i)
    (hmu : ∀ i j : Fin N, i ≤ j → mu j ≤ mu i)
    (hcontained : ∀ i, mu i ≤ lam i) :
    Fintype (Nipat lam mu hlam hmu hcontained) :=
  Fintype.ofEquiv _ (nipatSSYTEquiv lam mu hlam hmu hcontained).symm

end SymmetricFunctions
