import Lemma.Matrix.XEqExpAdd_MulSub_Get1_InftyOdotExp
open Matrix
open scoped Matrix


/--
Matrix form of the masked exponential identity in the \(1 - \mathfrak{M}\) orientation.
The Boolean mask \(\mathfrak{M}\) is cast into \(\mathbb{R}^*\) by \(\mathrm{toNat}\),
and off-support logits are sent to \(-\infty\). The exponential stays on the support,
and the off-support entries are infinitesimal.

This is the complementary orientation of
[the \(\mathfrak{M} - 1\) identity](?lemma=Matrix.XEqExpAdd_MulSub_Get1_InftyOdotExp).
\(\exp\) is entrywise, \(\odot\) is the Hadamard product, and \(\approx\) is entrywise closeness.
-/
@[path]
private lemma main
  {n : ℕ}
-- given
  (𝔐 : Bool ^ (n × n))
  (A : ℝ ^ (n × n)) :
-- imply
  (((A : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝔐 : ℝ* ^ (n × n))) * ∞).exp) ≈
    (A : ℝ* ^ (n × n)).exp ⊙ (𝔐 : ℝ* ^ (n × n)) := by
-- proof
  convert XEqExpAdd_MulSub_Get1_InftyOdotExp 𝔐 A using 2
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_scalar_apply, Matrix.of_apply]
  ring


-- created on 2020-12-27
-- updated on 2026-12-23
