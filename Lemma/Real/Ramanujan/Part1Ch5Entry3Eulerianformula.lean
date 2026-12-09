module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Real.Ramanujan.Part1Ch5Entry8Eulerianformula

@[expose] public section

open MathlibExt.Analysis.Ramanujan.Part1Ch5
open MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry4
open MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry8Eulerianformula


/--
[main](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry3Eulerianformula.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {z : ℂ}
-- given
  (hn : 1 ≤ n)
  (hz : ‖z‖ < Real.pi) :
-- imply
  Complex.exp z + 1 ≠ 0 ∧
    chapter5Psi n (-1 : ℂ) = (n.factorial : ℂ) ∧
    chapter5Psi n (1 : ℂ) =
    (2 : ℂ) ^ (n + 1) * ((2 : ℂ) ^ (n + 1) - 1) *
    (bernoulli (n + 1) : ℂ) / (n + 1 : ℂ) ∧
    HasSum (chapter5Entry8BernoulliTerm z)
    (1 / (Complex.exp z + 1)) ∧
    HasSum (chapter5Entry8PsiTerm z)
    (1 / (Complex.exp z + 1)) :=
-- proof
  Entry8Eulerianformula.ramanujan_part1_ch5_entry8_eulerianformula (n := n) (z := z) hn hz



-- created on 2026-10-20
-- updated on 2026-10-26

public alias MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry3Eulerianformula.ramanujan_part1_ch5_entry3_eulerianformula := main
