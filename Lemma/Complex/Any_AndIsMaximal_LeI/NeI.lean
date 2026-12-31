module
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[ideal_le_maximal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/AlgebraicIntegers.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [Nontrivial R]
  [IsNoetherianRing R]
  {I : Ideal R}
-- given
  (h_I : I ≠ ⊤) :
-- imply
  ∃ M : Ideal R, M.IsMaximal ∧ I ≤ M :=
-- proof
  I.exists_le_maximal h_I

/--
[ideal_le_maximal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/AlgebraicIntegers.lean)
-/
public abbrev AlgebraicIntegers.ideal_le_maximal := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-26
