import Mathlib
import Initialize.Tactic.Attr.Basic


/--
[directLimit_map_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/DirectLimitExact.lean)
-/
@[path]
private lemma directLimit_map_exact
  [CommRing R]
  [DecidableEq ι]
  [Preorder ι]
  [IsDirectedOrder ι]
  [Nonempty ι]
  {G : ι → Type*}
  [∀ i, AddCommGroup (G i)]
  [∀ i, Module R (G i)]
  {f : ∀ i j, i ≤ j → G i →ₗ[R] G j}
  [DirectedSystem G (f · · ·)]
  {G' : ι → Type*}
  [∀ i, AddCommGroup (G' i)]
  [∀ i, Module R (G' i)]
  {f' : ∀ i j, i ≤ j → G' i →ₗ[R] G' j}
  [DirectedSystem G' (f' · · ·)]
  {G'' : ι → Type*}
  [∀ i, AddCommGroup (G'' i)]
  [∀ i, Module R (G'' i)]
  {f'' : ∀ i j, i ≤ j → G'' i →ₗ[R] G'' j}
  [DirectedSystem G'' (f'' · · ·)]
-- given
  (p : ∀ i, G i →ₗ[R] G' i)
  (hp : ∀ i j h, p j ∘ₗ f i j h = f' i j h ∘ₗ p i)
  (q : ∀ i, G' i →ₗ[R] G'' i)
  (hq : ∀ i j h, q j ∘ₗ f' i j h = f'' i j h ∘ₗ q i)
  (exact_at : ∀ i, Function.Exact (p i) (q i)) :
-- imply
  Function.Exact (Module.DirectLimit.map p hp) (Module.DirectLimit.map q hq) := by
-- proof
  sorry


-- created on 2026-10-23
-- updated on 2026-12-31
