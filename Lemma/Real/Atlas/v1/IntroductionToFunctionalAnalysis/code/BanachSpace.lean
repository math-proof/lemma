module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Finset BigOperators
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[prod_banach_space](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToFunctionalAnalysis/code/BanachSpace.lean)
-/
@[path]
private lemma main
  {B₁ B₂ : Type*}
  [NormedAddCommGroup B₁]
  [NormedAddCommGroup B₂]
  [CompleteSpace B₁]
  [CompleteSpace B₂] :
-- imply
  CompleteSpace (WithLp 1 (B₁ × B₂)) :=
-- proof
  inferInstance
open Finset BigOperators


/--
[prod_banach_space](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToFunctionalAnalysis/code/BanachSpace.lean)
-/
public abbrev prod_banach_space := @_root_.main

/--
[cauchySeq_of_summable_norm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToFunctionalAnalysis/code/BanachSpace.lean)
-/
@[path]
private lemma cauchySeq_of_summable_norm_path
  [SeminormedAddCommGroup E]
  {v : ℕ → E}
-- given
  (hv : Summable fun n => ‖v n‖) :
-- imply
  CauchySeq fun m => ∑ i < m, v i :=
-- proof
  Eq.mpr (congrArg CauchySeq (funext fun m =>
    congrArg (fun s => Finset.sum s v) (Nat.Iio_eq_range m)))
    (cauchySeq_range_of_norm_bounded (hv.hasSum.tendsto_sum_nat.cauchySeq) (fun _ => le_rfl))


-- created on 2026-10-23
-- updated on 2026-12-30