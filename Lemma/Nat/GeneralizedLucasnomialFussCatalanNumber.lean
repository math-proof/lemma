module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.GeneralizedLucasnomialFussCatalanNumber
open MetaMathlibExt
public section


/--
[generalizedLucasnomialFussCatalan_vol24_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/GeneralizedLucasnomialFussCatalanNumber.lean)
-/
@[path]
private lemma main
  {P : LucasParameters}
  {a r n : ℕ} :
-- imply
  generalizedLucasnomialFussCatalan P a r n =
    generalizedLucasnomialFussCatalanRS P a r n :=
-- proof
  rfl


-- created on 2026-10-20
-- updated on 2026-11-30
