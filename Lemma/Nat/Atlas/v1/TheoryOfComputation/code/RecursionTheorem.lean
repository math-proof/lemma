module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.TheoryOfComputation.code.RecursionTheorem
open RecursionTheorem
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[recursion_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RecursionTheorem.lean)
-/
@[path]
private lemma main
  (C : TMCoding Γ)
  (t : C.TMIndex → C.TMIndex)
-- given
  (ht : C.IsComputable t) :
-- imply
  ∃ R : C.TMIndex, ∀ (w : List Γ), C.behavior R w = C.behavior (t R) w := by
-- proof
  let h : C.TMIndex → C.TMIndex := fun x => t (C.smn x x)
  have hh : C.IsComputable h :=
    C.isComputable_comp t (fun x => C.smn x x) ht C.isComputable_smn_diag
  obtain ⟨e₀, he₀⟩ := C.representable h hh
  exact ⟨C.smn e₀ e₀, he₀ e₀⟩


/--
[recursion_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RecursionTheorem.lean)
-/
public abbrev RecursionTheorem.recursion_theorem := @_root_.main



/--
[recursion_theorem_language](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RecursionTheorem.lean)
-/
@[path]
private lemma recursion_theorem_language_path
  {C : TMCoding Γ}
  {t : C.TMIndex → C.TMIndex}
-- given
  (ht : C.IsComputable t) :
-- imply
  ∃ R : C.TMIndex, C.languageOf R = C.languageOf (t R) := by
-- proof
  obtain ⟨R, hR⟩ := main C t ht
  exact ⟨R, Set.ext fun w => by
    simp only [TMCoding.languageOf, Set.mem_ofPred_eq, hR w]⟩


-- created on 2026-10-23
-- updated on 2026-12-30