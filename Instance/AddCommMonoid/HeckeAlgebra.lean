module
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Def.v1.Atlas.LieGroups.code.CompositionSeries
public import Lemma.Int.StandardFiltrationMultiplicity.eq.DimHomProjectiveContragredientVerma
public import Instance.v1.Atlas.LieGroups.code.HeckeKL
public import Abbrev.Type.CoxeterGroupData
@[expose] public section

noncomputable section

open Polynomial

attribute [instance] CoxeterGroupData.grpInst CoxeterGroupData.finInst
  CoxeterGroupData.decEq
instance HeckeAlgebra.instAddCommMonoid (C : CoxeterGroupData) :
    AddCommMonoid (HeckeAlgebra C) := Finsupp.instAddCommMonoid
end
