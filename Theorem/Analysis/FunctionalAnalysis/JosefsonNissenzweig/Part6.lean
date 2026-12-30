module
import all Def.Analysis.FunctionalAnalysis.JosefsonNissenzweig.Part7
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.RCLike.Extend
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Theorem.Analysis.FunctionalAnalysis.BanachLimit.Part5
public import Lemma.Set.Any_And_Eq_1AndAll_EqAndAll_Eq
public import Theorem.Set.Any_All_Any_All_LtNormSubOrHasUniformL1LowerBound.of.IsBounded_Range
public import Theorem.Analysis.FunctionalAnalysis.RosenthalL1.Part13
public import Def.Analysis.FunctionalAnalysis.JosefsonNissenzweig.Part7


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/FunctionalAnalysis/JosefsonNissenzweig.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/
section

namespace MathlibExt.Analysis.FunctionalAnalysis.JosefsonNissenzweigWanted

theorem jn_blockingChain_add (step : ℕ → JnBlocking) (k d : ℕ) :
    jnBlockingChain step (k + d) =
      jnBlockingComp (jnBlockingChain step k) (jnBlockingTailChain step k d) := by
  induction d with
  | zero => simp [jnBlockingTailChain, jn_blockingComp_id]
  | succ d ih =>
      rw [Nat.add_succ, jnBlockingChain, ih, jn_blockingComp_assoc]
      rfl

end MathlibExt.Analysis.FunctionalAnalysis.JosefsonNissenzweigWanted
end
