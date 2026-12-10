module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
open ArithmeticFunction


/--
[IsCompletelyMultiplicative.map_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/CompletelyMultiplicative.lean)
-/
@[path]
private lemma isCompletelyMultiplicative_map_mul
  [Mul R] [Zero R]
  {f : ArithmeticFunction R}
  {m n : ℕ}
-- given
  (hf : f.IsCompletelyMultiplicative) :
-- imply
  f (m * n) = f m * f n :=
-- proof
  hf m n

/--
[IsCompletelyMultiplicative.isMultiplicative](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/CompletelyMultiplicative.lean)
-/
@[path]
private lemma main
  [MonoidWithZero R]
  {f : ArithmeticFunction R}
-- given
  (hf : f.IsCompletelyMultiplicative)
  (h0 : f 1 = 1) :
-- imply
  f.IsMultiplicative :=
-- proof
  ⟨h0, fun _ => hf _ _⟩


-- created on 2026-10-20
-- updated on 2026-12-10
