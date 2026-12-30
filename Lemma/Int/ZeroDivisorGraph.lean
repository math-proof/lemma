module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.RingTheory.ZeroDivisorGraph
open ZeroDivisorGraph
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[exists_vertex_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/ZeroDivisorGraph.lean)
-/
@[path]
private lemma main
  {R : Type u} [CommRing R]
  {r : R} :
-- imply
  (∃ v : Vertex R, (v : R) = r) ↔ (r ≠ 0 ∧ r ∉ nonZeroDivisors R) := by
-- proof
  constructor
  · rintro ⟨v, rfl⟩
    exact v.property
  · rintro ⟨h0, hmem⟩
    exact ⟨⟨r, h0, hmem⟩, rfl⟩


/--
[exists_vertex_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/ZeroDivisorGraph.lean)
-/
public abbrev ZeroDivisorGraph.exists_vertex_iff := @_root_.main


/--
[adj_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/ZeroDivisorGraph.lean)
-/
@[path]
private lemma adj_iff_path
  {R : Type u} [CommRing R]
  {v w : Vertex R} :
-- imply
  (zeroDivisorGraph R).Adj v w ↔ v ≠ w ∧ (v : R) * (w : R) = 0 := by
-- proof
  unfold zeroDivisorGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, by rw [mul_comm]; exact h⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩


-- created on 2026-10-20
-- updated on 2026-12-30