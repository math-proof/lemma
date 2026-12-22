module
public import Def.v1.Atlas.Buildings.code.Building.IwahoriGLnHelpers
open Matrix DVRContext


/--
[main](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/IwahoriGLnHelpers.lean)
-/
@[path]
private lemma main
  {C : DVRContext} [DVRClosureGL2 C]
  {n : ℕ}
  {i j : Fin n}
  {c : C.k}
-- given
  (h_ne : i ≠ j) :
-- imply
  (elimMatrix C i j h_ne c).val = transvection i j c :=
-- proof
  rfl


-- created on 2026-10-23
-- updated on 2026-12-21
