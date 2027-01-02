module
public import Theorem.v1.Atlas.Buildings.code.SphericalBuilding.GLnBaseFlag.Part2
@[expose] public section


/-- The standard flag witnesses the existence of a `BaseFlagHyp k n`, providing a fixed
maximal flag to which we may refine arbitrary subspaces. -/
noncomputable def GLnBuilding.baseFlagHyp (k : Type*) [Field k] (n : ℕ) : BaseFlagHyp k n where
  base_chain := stdFlagChain k n
  base_chain_is_chain := stdFlagChain_isChain k n
  base_chain_length := stdFlagChain_length k n
  base_chain_proper := stdFlagChain_proper k n
