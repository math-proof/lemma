module
public import Lemma.Bool.Atlas.v1.BooleanFunctions.code.Monotone.booleanFourier.flipCoord_flipCoord
public import Theorem.GetElem.EqGet.Fin.FunctionFin
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open BooleanFourier Bool


/--
[le_flipCoord_of_false](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/Monotone.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {x : Fin n → Bool}
  {i : Fin n}
-- given
  (h' : x[i] = false) :
-- imply
  x ≤ flipCoord x i := by
-- proof
  intro j; simp only [flipCoord, Function.update]
  split_ifs with h
  ·
    subst h
    simp only [GetElem.fin] at h'
    rw [h']
    exact Bool.false_le _
  · exact le_refl _


public abbrev BooleanFourier.le_flipCoord_of_false
  {n : ℕ}
  {x : Fin n → Bool}
  {i : Fin n}
-- given
  (h' : x[i] = false) :
-- imply
  x ≤ flipCoord x i :=
-- proof
  main h'


-- created on 2026-10-23
-- updated on 2026-12-16
