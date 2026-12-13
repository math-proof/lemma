module
public import Lemma.Int.RothFinsuppL1_Single.eq.NatAbs
public import Lemma.Finset.RothFinsuppL1_Sum.le.Sum_RothFinsuppL1
open MathlibExt.NumberTheory.RothAuxiliary Int Finset


/--
[rothAddMonoidAlgebraL1_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  [Add M]
-- given
  (f g : AddMonoidAlgebra ℤ M) :
-- imply
  rothFinsuppL1 (f * g).coeff ≤
    rothFinsuppL1 f.coeff * rothFinsuppL1 g.coeff := by
-- proof
  rw [AddMonoidAlgebra.mul_def, Finsupp.sum, AddMonoidAlgebra.coeff_sum]
  calc
    _ ≤ ∑ a ∈ f.coeff.support,
          rothFinsuppL1 ((g.coeff.sum fun b d ↦
            AddMonoidAlgebra.single (a + b) (f.coeff a * d)).coeff) :=
      RothFinsuppL1_Sum.le.Sum_RothFinsuppL1 f.coeff.support _
    _ = ∑ a ∈ f.coeff.support,
          rothFinsuppL1 (g.coeff.sum fun b d ↦
            Finsupp.single (a + b) (f.coeff a * d)) := by
      congr with a
      rw [Finsupp.sum, AddMonoidAlgebra.coeff_sum]
      rfl
    _ = ∑ a ∈ f.coeff.support,
          rothFinsuppL1 (∑ b ∈ g.coeff.support,
            Finsupp.single (a + b) (f.coeff a * g.coeff b)) := by
      congr with a
    _ ≤ ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support,
          rothFinsuppL1 (Finsupp.single (a + b) (f.coeff a * g.coeff b)) := by
      gcongr with a _
      apply RothFinsuppL1_Sum.le.Sum_RothFinsuppL1 g.coeff.support _
    _ = ∑ a ∈ f.coeff.support,
          (f.coeff a).natAbs * rothFinsuppL1 g.coeff := by
      congr with a
      simp only [RothFinsuppL1_Single.eq.NatAbs, Int.natAbs_mul]
      unfold rothFinsuppL1
      rw [Finset.mul_sum]
    _ = rothFinsuppL1 f.coeff * rothFinsuppL1 g.coeff := by
      unfold rothFinsuppL1
      rw [Finset.sum_mul]


-- created on 2026-10-21
-- updated on 2026-12-12
