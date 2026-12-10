module
public import Initialize.Tactic.Attr.Basic
public import Structure.NumberTheory.AbGeneralizedFibonacciSequence
open MetaMathlibExt


/--
[AbGeneralizedFibonacciSequence.ext](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/AbGeneralizedFibonacciSequence.lean)
-/
@[path]
private lemma main
  {x y : AbGeneralizedFibonacciSequence}
-- given
  (ha : x.a = y.a)
  (hb : x.b = y.b)
  (hF : x.F = y.F) :
-- imply
  x = y := by
-- proof
  cases x
  cases y
  subst ha
  subst hb
  subst hF
  rfl


-- created on 2026-10-20
-- updated on 2026-12-10
