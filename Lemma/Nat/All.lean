import Lemma.Nat.All.of.All
import Initialize.Tactic.Attr.Basic
open Nat


@[path]
private lemma limits.subst.offset
  {f : ℤ → Prop}
  {a b d : ℤ} :
-- imply
  (∀ n ∈ Set.Ico a b, f n) ↔ ∀ n ∈ Set.Ico (a - d) (b - d), f (n + d) := by
-- proof
  refine ⟨fun h n hn => h (n + d) ?_, All.of.All.limits.subst.offset.given⟩
  simp only [Set.mem_Ico] at hn ⊢
  omega

@[path]
private lemma forall_const_of_true
  {r : Prop}
-- given
  (h : r) :
-- imply
  ∀ _ : α, r :=
-- proof
  fun _ => h


@[path]
private lemma subst
  {e : α}
  {p : α → Prop}
-- given
  (h : p e) :
-- imply
  ∀ e' ∈ ({e} : Set α), p e' := by
-- proof
  intro e' he'
  rw [Set.mem_singleton_iff.mp he']
  exact h


@[path]
private lemma domain_defined
  {D : Set α}
  {p : α → Prop}
-- given
  (h : ∀ x, x ∈ D → p x) :
-- imply
  ∀ x ∈ D, p x :=
-- proof
  h


-- created on 2026-09-27
-- updated on 2026-12-13
