module
public import Instance.v1.Atlas.ProjectionTheory.code.EpsilonBadPairs
@[expose] public section


/-- The bad-pairs counting function BP_ε(b) = #{(a₁, a₂) ∈ N(b)² : (a₁, a₂) is ε-bad}
from the BSG analysis. -/
noncomputable def BSG.badPairsCount {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (X : Finset (α × β)) (K ε : ℝ) (b : β) : ℕ :=
  ((neighborhood X b) ×ˢ (neighborhood X b)).filter
    (fun (p : α × α) => IsEpsilonBad X K ε p.1 p.2) |>.card
