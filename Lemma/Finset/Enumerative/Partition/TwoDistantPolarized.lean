import Initialize.Tactic.Attr.Basic
import Def.Nat.SimeqOmegaTwoDistantPolarized_Bset
open MetaMathlibExt


/--
[partitions_two_distant_eq_polarized](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/TwoDistantPolarized.lean)
-/
@[path]
private lemma main
  {n : ℕ} :
-- imply
  Fintype.card {p : Nat.Partition n //
    p.parts.Nodup ∧ ∀ a ∈ p.parts, ∀ b ∈ p.parts, a < b → a + 2 ≤ b} =
    Fintype.card {p : Nat.Partition n //
    p.parts.Nodup ∧ ∀ e ∈ p.parts, e % 2 = 0 →
    2 * (p.parts.filter (fun i => i % 2 = 1)).card < e} :=
-- proof
  Fintype.card_congr ((TwoDistantPolarized.e1 n).trans (Nat.e2 n))


-- created on 2026-10-20
-- updated on 2026-12-28
