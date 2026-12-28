module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.Convex.Birkhoff
public import Def.v1.Atlas.AnAlgorithmistsToolkit.code.Matchings.Part2
public import Structure.Matchings.PartialMatching.SizedMatching.FinsetProdFinS.All_Adj_1_2.All_ImpIn_EdgesImp_ImpEqS.All_ImpIn_EdgesImp_ImpEqS.EqCardEdges
@[expose] public section


namespace Matchings.PartialMatching

section

variable {n : ℕ} {G : BipartiteGraph n} (M : PartialMatching G)

instance sizedMatchingDecEq {n : ℕ} {G : BipartiteGraph n} {k : ℕ} :
    DecidableEq (SizedMatching G k) := by
  intro a b
  have h : a = b ↔ a.edges = b.edges := by
    constructor
    · intro h; subst h; rfl
    · intro h; cases a; cases b; simp only [SizedMatching.mk.injEq] at h ⊢; exact h
  rw [h]; exact inferInstance

end

end Matchings.PartialMatching
