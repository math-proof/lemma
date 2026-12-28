module
public import Def.v1.Atlas.AnAlgorithmistsToolkit.code.Matchings.Part3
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
public import Instance.DecidableEq.SizedMatching
public import Instance.Fintype.SizedMatching
@[expose] public section


namespace Matchings.PartialMatching

section

variable {n : ℕ} {G : BipartiteGraph n} (M : PartialMatching G)

noncomputable instance chainVertexFintype {n : ℕ} {G : BipartiteGraph n} :
    Fintype (ChainVertex G) :=
  inferInstanceAs (Fintype (SizedMatching G n ⊕ SizedMatching G (n - 1)))

end

end Matchings.PartialMatching
