module
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Polynomial
open scoped Classical


/--
[card_roots_le_deg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CardRootsLeDeg.lean)
-/
@[path]
private lemma main
  [CommRing K]
  [IsDomain K]
  {p : K[X]} :
-- imply
  (p.roots.toFinset.card : ℕ) ≤ p.natDegree :=
-- proof
  (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)

/--
[card_roots_le_deg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CardRootsLeDeg.lean)
-/
public abbrev card_roots_le_deg := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-25
