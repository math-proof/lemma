module
public import Initialize.Tactic.Attr.Basic
public import Syntax.LinearAlgebra.Matrix.Pow
public import Def.Order.PosetMatrix
open MetaMathlibExt


/--
[IsPosetMatrix.upper](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Order/PosetMatrix.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {M : Bool ^ [n, n]}
-- given
  (h : IsPosetMatrix n M) :
-- imply
  ∀ i j : Fin n, (j : ℕ) < (i : ℕ) → M i j = false :=
-- proof
  h.1

/--
[IsPosetMatrix.diagonal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Order/PosetMatrix.lean)
-/
@[path]
private lemma diagonal
  {n : ℕ}
  {M : Bool ^ [n, n]}
-- given
  (h : IsPosetMatrix n M) :
-- imply
  ∀ i : Fin n, M i i = true :=
-- proof
  h.2.1

/--
[IsPosetMatrix.transitive](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Order/PosetMatrix.lean)
-/
@[path]
private lemma transitive
  {n : ℕ}
  {M : Bool ^ [n, n]}
-- given
  (h : IsPosetMatrix n M) :
-- imply
  ∀ i j k : Fin n, M i j = true → M j k = true → M i k = true :=
-- proof
  h.2.2

/--
[IsPosetMatrix.rel_refl](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Order/PosetMatrix.lean)
-/
@[path]
private lemma rel_refl
  {n : ℕ}
  {M : Bool ^ [n, n]}
  {i : Fin n}
-- given
  (h : IsPosetMatrix n M) :
-- imply
  IsPosetMatrix.Rel M i i :=
-- proof
  h.2.1 i

/--
[IsPosetMatrix.rel_trans](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Order/PosetMatrix.lean)
-/
@[path]
private lemma rel_trans
  {n : ℕ}
  {M : Bool ^ [n, n]}
  {i j k : Fin n}
-- given
  (h : IsPosetMatrix n M)
  (hij : IsPosetMatrix.Rel M i j)
  (hjk : IsPosetMatrix.Rel M j k) :
-- imply
  IsPosetMatrix.Rel M i k :=
-- proof
  h.2.2 i j k hij hjk


-- created on 2026-10-20
-- updated on 2026-12-12
