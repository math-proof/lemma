module
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
public import Theorem.v1.Atlas.Buildings.code.SphericalBuilding.BasisFromFlagProof
open GLnBuilding


/--
[strictMono_nat_id](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/BasisFromFlagProof.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {g : Fin (n + 1) → ℕ}
-- given
  (h₀ : StrictMono g)
  (h₁ : g ⟨0, Nat.zero_lt_succ n⟩ = 0)
  (h₂ : g ⟨n, Nat.lt_succ_of_le le_rfl⟩ = n) :
-- imply
  ∀ j : Fin (n + 1), g[j.1]'j.isLt = j.val := by
-- proof
  apply GLnBuilding.strictMono_nat_id g h₀ h₁ h₂

/--
[linearIndependent_of_not_mem_span_predecessors](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/BasisFromFlagProof.lean)
-/
@[path]
private lemma linearIndependent_of_not_mem_span_predecessors_eq
  [Field k]
  [AddCommGroup V] [Module k V]
  {m : ℕ}
  {v : Fin m → V}
-- given
  (h : ∀ j : Fin m, v[j.1]'j.isLt ∉ Submodule.span k (v '' {i : Fin m | i.val < j.val})) :
-- imply
  LinearIndependent k v := by
-- proof
  apply GLnBuilding.linearIndependent_of_not_mem_span_predecessors v h


-- created on 2026-10-23
-- updated on 2026-12-17
