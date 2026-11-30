module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.NarayanaPolynomial
open MetaMathlibExt
public section


/--
[narayanaPolynomialCoeff_succ_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/NarayanaPolynomial.lean)
-/
@[path]
lemma MetaMathlibExt.narayanaPolynomialCoeff_succ_succ
  {n k : ℕ} :
-- imply
  narayanaPolynomialCoeff (n + 1) (k + 1) =
    narayana ⟨n + 1, Nat.succ_pos n⟩ ⟨k + 1, Nat.succ_pos k⟩ :=
-- proof
  rfl


-- created on 2026-10-20
-- updated on 2026-11-30
