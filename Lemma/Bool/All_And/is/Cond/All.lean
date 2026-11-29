import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.All_And.is.Cond.All)
- [comm](?lemma=Bool.All_And.is.Cond.All)
- [mp](?lemma=Bool.All_And.is.Cond.All)
- [mpr](?lemma=Bool.All_And.is.Cond.All)
-/
@[path, comm, mp, mpr]
private lemma main
  [Nonempty α]
  {p : Prop}
  {q : α → Prop} :
-- imply
  (∀ x : α, p ∧ q x) ↔ p ∧ ∀ x : α, q x :=
-- proof
  forall_and_left p q


@[path, comm, mp, mpr]
private lemma set
  {p : Prop}
  {q : α → Prop}
  {S : Set α}
-- given
  (h : S.Nonempty) :
-- imply
  (∀ x ∈ S, p ∧ q x) ↔ p ∧ ∀ x ∈ S, q x := by
-- proof
  constructor
  ·
    intro h_all
    obtain ⟨x, hx⟩ := h
    exact ⟨(h_all x hx).left, fun y hy => (h_all y hy).right⟩
  ·
    intro ⟨hp, hq⟩ x hx
    exact ⟨hp, hq x hx⟩


@[path, comm, mp, mpr]
private lemma finset
  {p : Prop}
  {q : α → Prop}
  {S : Finset α}
-- given
  (h : S.Nonempty) :
-- imply
  (∀ x ∈ S, p ∧ q x) ↔ p ∧ ∀ x ∈ S, q x := by
-- proof
  constructor
  ·
    intro h_all
    obtain ⟨x, hx⟩ := h
    exact ⟨(h_all x hx).left, fun y hy => (h_all y hy).right⟩
  ·
    intro ⟨hp, hq⟩ x hx
    exact ⟨hp, hq x hx⟩


-- created on 2018-12-24
-- updated on 2026-10-26
