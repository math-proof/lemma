/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SelfReference.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Notation.v1.Atlas.TheoryOfComputation.code.Reductions
public import Def.v1.Atlas.TheoryOfComputation.code.Decidability.Part13
public import Theorem.Nat.Atlas.v1.TheoryOfComputation.code.Decidability
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic.Set
public import Def.v1.Atlas.TheoryOfComputation.code.SelfReference.Part3
public import Structure.SelfReference.SelfRefFrameworkExt.SelfRefFramework.TMDescription.All_HaltsWithOutputMachineB_CombineDescQToSelfRefFramework_Encode
public import Structure.SelfReference.TapeOutputFixedPoint.FunctionList_FunctionListS.TMDescription.All_HaltsWithOutputFixedTM
@[expose] public section


namespace TuringMachine

open TuringMachine
/-- An abstract acceptable indexing ("coding") of Turing machines over alphabet `Γ`,
sufficient to formalize the Recursion / Fixed-point theorems and the MIN_TM
unrecognizability proof. It records:
* an index type `TMIndex` with an `encode`/`decode` pair and language assignment;
* a pairing function `pair` on strings;
* an `smn` function with the standard `s-m-n` specification;
* a notion `IsComputable` of computable index transformations, closed under the
  needed operations (composition, applying `smn`, and the diagonal `x ↦ smn x x`);
* `representable`: every computable `h : TMIndex → TMIndex` is "implemented" by
  some index `e₀`, i.e. `languageOf (smn e₀ x) = languageOf (h x)`;
* `languages_beyond_length`: arbitrarily long codes are needed to span all
  languages — there exist indices whose language differs from all shorter ones;
* `recognizable_enumSearch_computable`: a recognizable set of codes plus an
  enumeration witness `t` that strictly increases code-length yields a
  computable `t`. -/
structure TMCoding (Γ : Type) where
  TMIndex : Type
  encode : TMIndex → List Γ
  languageOf : TMIndex → Set (List Γ)
  decode : List Γ → Option TMIndex
  decode_encode : ∀ M : TMIndex, decode (encode M) = some M
  pair : List Γ → List Γ → List Γ
  pair_injective : ∀ a b c d, pair a b = pair c d → a = c ∧ b = d
  smn : TMIndex → TMIndex → TMIndex
  smn_spec : ∀ (e x : TMIndex) (w : List Γ),
    w ∈ languageOf (smn e x) ↔ (pair w (encode x)) ∈ languageOf e
  IsComputable : (TMIndex → TMIndex) → Prop
  representable : ∀ (h : TMIndex → TMIndex), IsComputable h →
    ∃ e : TMIndex, ∀ x : TMIndex,
      languageOf (smn e x) = languageOf (h x)
  isComputable_smn_diag : IsComputable (fun x => smn x x)
  isComputable_comp : ∀ (f g : TMIndex → TMIndex),
    IsComputable f → IsComputable g → IsComputable (f ∘ g)
  isComputable_smn_apply : ∀ (e : TMIndex), IsComputable (smn e)
  languages_beyond_length : ∀ n : ℕ, ∃ M : TMIndex,
    ∀ M' : TMIndex, (encode M').length < n → languageOf M' ≠ languageOf M
  recognizable_enumSearch_computable :
    ∀ (P : TMIndex → Prop),
      IsTuringRecognizable {s : List Γ | ∃ M : TMIndex, encode M = s ∧ P M} →
      ∀ (t : TMIndex → TMIndex),
        (∀ M, P (t M) ∧ (encode M).length < (encode (t M)).length) →
        IsComputable t

end TuringMachine
