module
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.LinearAlgebra.Quotient.Pi
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Def.v1.Atlas.NumberTheoryI.code.Cor2328
public import Theorem.Nat.Atlas.v1.NumberTheoryI.code.Cor2328
public import Def.v1.Atlas.NumberTheoryI.code.TateCohomology.Part2
open Finset CategoryTheory


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/TateCohomology.lean -/
namespace TateCohomology

variable {k : Type u} [CommRing k] {G : Type u} [Group G] [Fintype G]

noncomputable instance tateH0.module (A : Rep k G) : Module k (tateH0 A) :=
  Submodule.Quotient.module _

end TateCohomology
