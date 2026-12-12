module
import Initialize.Tactic.Attr.Basic
public import Theorem.Analysis.SpecialFunctions.Elliptic.Function
open PeriodPair


/--
[Function](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/Elliptic/Function.lean)
-/
@[path]
private lemma main
-- given
  (L : PeriodPair)
  (c : ℂ) :
-- imply
  L.IsLatticePeriodic fun _ ↦ c :=
-- proof
  isLatticePeriodic_const L c

/--
[Function](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/Elliptic/Function.lean)
-/
@[path]
private lemma isEllipticFunction_const_eq
-- given
  (L : PeriodPair)
  (c : ℂ) :
-- imply
  L.IsEllipticFunction fun _ ↦ c :=
-- proof
  IsEllipticFunction.const L c

/--
[Function](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/Elliptic/Function.lean)
-/
@[path]
private lemma isEllipticFunction_add_eq
  {L : PeriodPair}
  {f g : ℂ → ℂ}
-- given
  (h₀ : L.IsEllipticFunction f)
  (h₁ : L.IsEllipticFunction g) :
-- imply
  L.IsEllipticFunction (f + g) :=
-- proof
  IsEllipticFunction.add h₀ h₁

/--
[Function](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/Elliptic/Function.lean)
-/
@[path]
private lemma isEllipticFunction_mul_eq
  {L : PeriodPair}
  {f g : ℂ → ℂ}
-- given
  (h₀ : L.IsEllipticFunction f)
  (h₁ : L.IsEllipticFunction g) :
-- imply
  L.IsEllipticFunction (f * g) :=
-- proof
  IsEllipticFunction.mul h₀ h₁


-- created on 2026-10-11
-- updated on 2026-12-12
