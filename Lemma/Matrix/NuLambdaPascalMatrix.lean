module
public import Initialize.Tactic.Attr.Basic
public import Def.LinearAlgebra.Matrix.NuLambdaPascalMatrix
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open scoped BigOperators
open MetaMathlibExt


public abbrev MetaMathlibExt.IsNuLambdaPascalMatrix.finite_support
  {N n i j : ℕ}
  {ν l : ℂ}
  {β : Fin N → ℂ}
  {S : ℕ → ℕ → ℂ}
-- given
  (hn : n > 0)
  (h : IsNuLambdaPascalMatrix N n ν l β S hn)
  (hij : 2 * n ≤ i ∨ 2 * n ≤ j) :
-- imply
  S i j = 0 :=
-- proof
  h.1 i j hij

public abbrev MetaMathlibExt.IsNuLambdaPascalMatrix.skew
  {N n i j : ℕ}
  {ν l : ℂ}
  {β : Fin N → ℂ}
  {S : ℕ → ℕ → ℂ}
-- given
  (hn : n > 0)
  (h : IsNuLambdaPascalMatrix N n ν l β S hn) :
-- imply
  S i j = -S j i :=
-- proof
  h.2.1 i j

public abbrev MetaMathlibExt.IsNuLambdaPascalMatrix.corner
  {N n : ℕ}
  {ν l : ℂ}
  {β : Fin N → ℂ}
  {S : ℕ → ℕ → ℂ}
-- given
  (hn : n > 0)
  (h : IsNuLambdaPascalMatrix N n ν l β S hn) :
-- imply
  S (2 * n - 2) (2 * n - 1) = 1 :=
-- proof
  h.2.2.1

public abbrev MetaMathlibExt.IsNuLambdaPascalMatrix.last_column
  {N n j : ℕ}
  {ν l : ℂ}
  {β : Fin N → ℂ}
  {S : ℕ → ℕ → ℂ}
-- given
  (hn : n > 0)
  (h : IsNuLambdaPascalMatrix N n ν l β S hn)
  (hj : j < 2 * n - 2) :
-- imply
  S j (2 * n - 1) = ∑ t : Fin N, β[t] * S (j + t.val + 1) (2 * n - 1) :=
-- proof
  h.2.2.2.1 j hj

public abbrev MetaMathlibExt.IsNuLambdaPascalMatrix.interior
  {N n i j : ℕ}
  {ν l : ℂ}
  {β : Fin N → ℂ}
  {S : ℕ → ℕ → ℂ}
-- given
  (hn : n > 0)
  (h : IsNuLambdaPascalMatrix N n ν l β S hn)
  (hi : i < 2 * n - 1)
  (hj : j < 2 * n - 1) :
-- imply
  S i j = l * S (i + 1) (j + 1) + ν * (S (i + 1) j + S i (j + 1)) :=
-- proof
  h.2.2.2.2 i j hi hj


/--
[IsNuLambdaPascalMatrix.finite_support](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/NuLambdaPascalMatrix.lean)
-/
@[path]
private lemma main
  {N n i j : ℕ}
  {ν l : ℂ}
  {β : Fin N → ℂ}
  {S : ℕ → ℕ → ℂ}
-- given
  (hn : n > 0)
  (h : IsNuLambdaPascalMatrix N n ν l β S hn)
  (hij : 2 * n ≤ i ∨ 2 * n ≤ j) :
-- imply
  S i j = 0 :=
-- proof
  _root_.MetaMathlibExt.IsNuLambdaPascalMatrix.finite_support hn h hij

/--
[IsNuLambdaPascalMatrix.skew](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/NuLambdaPascalMatrix.lean)
-/
@[path]
private lemma skew
  {N n i j : ℕ}
  {ν l : ℂ}
  {β : Fin N → ℂ}
  {S : ℕ → ℕ → ℂ}
-- given
  (hn : n > 0)
  (h : IsNuLambdaPascalMatrix N n ν l β S hn) :
-- imply
  S i j = -S j i :=
-- proof
  _root_.MetaMathlibExt.IsNuLambdaPascalMatrix.skew hn h

/--
[IsNuLambdaPascalMatrix.corner](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/NuLambdaPascalMatrix.lean)
-/
@[path]
private lemma corner
  {N n : ℕ}
  {ν l : ℂ}
  {β : Fin N → ℂ}
  {S : ℕ → ℕ → ℂ}
-- given
  (hn : n > 0)
  (h : IsNuLambdaPascalMatrix N n ν l β S hn) :
-- imply
  S (2 * n - 2) (2 * n - 1) = 1 :=
-- proof
  _root_.MetaMathlibExt.IsNuLambdaPascalMatrix.corner hn h

/--
[IsNuLambdaPascalMatrix.last_column](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/NuLambdaPascalMatrix.lean)
-/
@[path]
private lemma last_column
  {N n j : ℕ}
  {ν l : ℂ}
  {β : Fin N → ℂ}
  {S : ℕ → ℕ → ℂ}
-- given
  (hn : n > 0)
  (h : IsNuLambdaPascalMatrix N n ν l β S hn)
  (hj : j < 2 * n - 2) :
-- imply
  S j (2 * n - 1) = ∑ t : Fin N, β[t] * S (j + t.val + 1) (2 * n - 1) :=
-- proof
  _root_.MetaMathlibExt.IsNuLambdaPascalMatrix.last_column hn h hj

/--
[IsNuLambdaPascalMatrix.interior](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/NuLambdaPascalMatrix.lean)
-/
@[path]
private lemma interior_recurrence
  {N n i j : ℕ}
  {ν l : ℂ}
  {β : Fin N → ℂ}
  {S : ℕ → ℕ → ℂ}
-- given
  (hn : n > 0)
  (h : IsNuLambdaPascalMatrix N n ν l β S hn)
  (hi : i < 2 * n - 1)
  (hj : j < 2 * n - 1) :
-- imply
  S i j = l * S (i + 1) (j + 1) + ν * (S (i + 1) j + S i (j + 1)) :=
-- proof
  _root_.MetaMathlibExt.IsNuLambdaPascalMatrix.interior hn h hi hj


-- created on 2026-10-20
-- updated on 2026-12-13
