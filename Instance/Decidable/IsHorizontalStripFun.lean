module
public import Mathlib
public import Def.LinearAlgebra.Matrix.Determinant.LGV2.Part29
public import Def.Combinatorics.Young.OmegaInvolution.Part2
public import Def.Combinatorics.Enumerative.Partition.NPartition.Part9
public import Def.Combinatorics.Young.LittlewoodRichardson.Part17
public import Lemma.Matrix.LGV2
public import Lemma.Nat.NPartition
public import Def.Combinatorics.Young.PieriJacobiTrudi.Part19

public section

namespace SymmetricFunctions

variable {N : ℕ} {R : Type*} [CommRing R]

instance instDecidableIsHorizontalStripFun (lam mu : Fin N → ℕ) :
    Decidable (isHorizontalStripFun lam mu) :=
  Fintype.decidableForallFintype


end SymmetricFunctions
