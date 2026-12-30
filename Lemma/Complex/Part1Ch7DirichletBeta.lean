module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Analysis.SpecialFunctions.Part1Ch7DirichletBeta
open Ramanujan.Part1Ch7.DirichletBeta
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[Part1Ch7DirichletBeta](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7DirichletBeta.lean)
-/
@[path]
private lemma main :
-- imply
  ∀ a : ZMod 4, chapter7BetaCharacter (-a) = -chapter7BetaCharacter a :=
-- proof
  betaCharOdd


/--
[Part1Ch7DirichletBeta](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7DirichletBeta.lean)
-/
public abbrev betaCharOdd_eq := @_root_.main


/--
[Part1Ch7DirichletBeta](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7DirichletBeta.lean)
-/
@[path]
private lemma betaCharUnivFour_eq_path :
-- imply
  (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} :=
-- proof
  betaCharUnivFour


/--
[Part1Ch7DirichletBeta](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7DirichletBeta.lean)
-/
public abbrev betaCharUnivFour_eq := @_root_.betaCharUnivFour_eq_path


/--
[Part1Ch7DirichletBeta](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7DirichletBeta.lean)
-/
@[path]
private lemma betaCharSum_eq_path :
-- imply
  ∑ j : ZMod 4, chapter7BetaCharacter j = 0 :=
-- proof
  betaCharSum


/--
[Part1Ch7DirichletBeta](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7DirichletBeta.lean)
-/
public abbrev betaCharSum_eq := @_root_.betaCharSum_eq_path


/--
[Part1Ch7DirichletBeta](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7DirichletBeta.lean)
-/
@[path]
private lemma betaDirichletEntire_eq_path :
-- imply
  Differentiable ℂ chapter7DirichletBeta :=
-- proof
  betaDirichletEntire


/--
[Part1Ch7DirichletBeta](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7DirichletBeta.lean)
-/
public abbrev betaDirichletEntire_eq := @_root_.betaDirichletEntire_eq_path


/--
[Part1Ch7DirichletBeta](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7DirichletBeta.lean)
-/
@[path]
private lemma beta_char0_eq_path :
-- imply
  chapter7BetaCharacter 0 = 0 :=
-- proof
  Ramanujan.Part1Ch7.DirichletBeta.betaChar0


/--
[Part1Ch7DirichletBeta](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7DirichletBeta.lean)
-/
public abbrev beta_char0_eq := @_root_.beta_char0_eq_path

/--
[Part1Ch7DirichletBeta](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7DirichletBeta.lean)
-/
@[path]
private lemma beta_char1_eq_path :
-- imply
  chapter7BetaCharacter 1 = 1 :=
-- proof
  Ramanujan.Part1Ch7.DirichletBeta.betaChar1


/--
[Part1Ch7DirichletBeta](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7DirichletBeta.lean)
-/
public abbrev beta_char1_eq := @_root_.beta_char1_eq_path

/--
[Part1Ch7DirichletBeta](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7DirichletBeta.lean)
-/
@[path]
private lemma beta_char2_eq_path :
-- imply
  chapter7BetaCharacter 2 = 0 :=
-- proof
  Ramanujan.Part1Ch7.DirichletBeta.betaChar2


/--
[Part1Ch7DirichletBeta](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7DirichletBeta.lean)
-/
public abbrev beta_char2_eq := @_root_.beta_char2_eq_path

/--
[Part1Ch7DirichletBeta](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7DirichletBeta.lean)
-/
@[path]
private lemma beta_char3_eq_path :
-- imply
  chapter7BetaCharacter 3 = -1 :=
-- proof
  Ramanujan.Part1Ch7.DirichletBeta.betaChar3


-- created on 2026-10-10
-- updated on 2026-12-30