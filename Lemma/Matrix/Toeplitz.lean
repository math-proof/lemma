module
public import Initialize.Tactic.Attr.Basic
public import Def.LinearAlgebra.Matrix.Toeplitz
public import Syntax.LinearAlgebra.Matrix.Pow
open MetaMathlibExt


public abbrev MetaMathlibExt.isToeplitzMatrix_of_witness
  {n : ℕ}
  {A : ℝ ^ [(n + 1), (n + 1)]}
  {c : ℤ → ℝ}
-- given
  (h : ∀ i j, A i j = c ((i.val : ℤ) - (j.val : ℤ))) :
-- imply
  IsToeplitzMatrix A :=
-- proof
  ⟨c, h⟩

public abbrev MetaMathlibExt.isSymmetricToeplitzMatrix_of_witness
  {n : ℕ}
  {A : ℝ ^ [(n + 1), (n + 1)]}
  {c : ℤ → ℝ}
-- given
  (hsym : ∀ k : ℤ, c (-k) = c k)
  (h : ∀ i j, A i j = c ((i.val : ℤ) - (j.val : ℤ))) :
-- imply
  IsSymmetricToeplitzMatrix A :=
-- proof
  ⟨c, hsym, h⟩

/--
[isToeplitzMatrix_of_witness](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/Toeplitz.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {A : ℝ ^ [(n + 1), (n + 1)]}
  {c : ℤ → ℝ}
-- given
  (h : ∀ i j, A i j = c ((i.val : ℤ) - (j.val : ℤ))) :
-- imply
  IsToeplitzMatrix A :=
-- proof
  isToeplitzMatrix_of_witness h

/--
[isSymmetricToeplitzMatrix_of_witness](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/Toeplitz.lean)
-/
@[path]
private lemma isSymmetricToeplitzMatrix_of_witness
  {n : ℕ}
  {A : ℝ ^ [(n + 1), (n + 1)]}
  {c : ℤ → ℝ}
-- given
  (hsym : ∀ k : ℤ, c (-k) = c k)
  (h : ∀ i j, A i j = c ((i.val : ℤ) - (j.val : ℤ))) :
-- imply
  IsSymmetricToeplitzMatrix A :=
-- proof
  _root_.MetaMathlibExt.isSymmetricToeplitzMatrix_of_witness hsym h

/--
[IsSymmetricToeplitzMatrix.isToeplitz](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/Toeplitz.lean)
-/
@[path]
private lemma isToeplitz
  {n : ℕ}
  {A : ℝ ^ [(n + 1), (n + 1)]}
-- given
  (h : IsSymmetricToeplitzMatrix A) :
-- imply
  IsToeplitzMatrix A := by
-- proof
  obtain ⟨c, _, hr⟩ := h
  exact ⟨c, hr⟩

/--
[IsSymmetricToeplitzMatrix.entry_comm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/Toeplitz.lean)
-/
@[path]
private lemma entry_comm
  {n : ℕ}
  {A : ℝ ^ [(n + 1), (n + 1)]}
  {i j : Fin (n + 1)}
-- given
  (h : IsSymmetricToeplitzMatrix A) :
-- imply
  A i j = A j i := by
-- proof
  obtain ⟨c, hsym, hr⟩ := h
  have hdiff : (i.val : ℤ) - (j.val : ℤ) = -((j.val : ℤ) - (i.val : ℤ)) := by
    omega
  rw [hr i j, hr j i, hdiff, hsym]


-- created on 2026-10-20
-- updated on 2026-12-12
