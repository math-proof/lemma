module
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[hilbert_basis_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/NoetherianRings.lean)
-/
@[path]
private lemma main
  {R : Type*}
  [CommRing R]
  [IsNoetherianRing R] :
-- imply
  IsNoetherianRing (Polynomial R) :=
-- proof
  Polynomial.isNoetherianRing

/--
[hilbert_basis_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/NoetherianRings.lean)
-/
public abbrev NoetherianRings.hilbert_basis_theorem := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-25
