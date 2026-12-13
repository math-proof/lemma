module
public import Def.NumberTheory.RothAuxiliary.Part2
public import Lemma.Int.RothFinsuppL1Add.le.AddRothSFinsuppL1
public import Lemma.Int.RothFinsuppL1CoeffMul.le.MulRothSFinsuppL1Coeff
open MathlibExt.NumberTheory.RothAuxiliary Polynomial Int Finset


public abbrev finsuppL1_single
  {α : Type*}
-- given
  (a : α)
  (c : ℤ) :
-- imply
  rothFinsuppL1 (Finsupp.single a c) = c.natAbs :=
-- proof
  RothFinsuppL1_Single.eq.NatAbs a c

public abbrev finsuppL1_add
  {α : Type*}
-- given
  (f g : Finsupp α ℤ) :
-- imply
  rothFinsuppL1 (f + g) ≤ rothFinsuppL1 f + rothFinsuppL1 g :=
-- proof
  RothFinsuppL1Add.le.AddRothSFinsuppL1 f g

public abbrev finsuppL1_finset_sum
  {α ι : Type*}
-- given
  (s : Finset ι)
  (f : ι → Finsupp α ℤ) :
-- imply
  rothFinsuppL1 (∑ a ∈ s, f a) ≤ ∑ a ∈ s, rothFinsuppL1 (f a) :=
-- proof
  RothFinsuppL1_Sum.le.Sum_RothFinsuppL1 s f

public abbrev addMonoidAlgebraL1_mul
  {M : Type*} [Add M]
-- given
  (f g : AddMonoidAlgebra ℤ M) :
-- imply
  rothFinsuppL1 (f * g).coeff ≤
    rothFinsuppL1 f.coeff * rothFinsuppL1 g.coeff :=
-- proof
  RothFinsuppL1CoeffMul.le.MulRothSFinsuppL1Coeff f g


/--
[rothPolyL1_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
-- given
  (P Q : ℤ[X]) :
-- imply
  rothPolyL1 (P * Q) ≤ rothPolyL1 P * rothPolyL1 Q := by
-- proof
  unfold rothPolyL1
  rw [toFinsupp_mul]
  apply RothFinsuppL1CoeffMul.le.MulRothSFinsuppL1Coeff


-- created on 2026-10-21
-- updated on 2026-12-14
