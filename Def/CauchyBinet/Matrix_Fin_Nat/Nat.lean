module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.CauchyBinet

/-- The Pascal matrix with entries C(i+j, i).
    (Proposition prop.det.pascal-LU)

    Note: We use 0-indexing, so entry (i,j) is C(i+j, i). -/
def pascalMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => (i.val + j.val).choose i.val

/-- The lower triangular factor L in the LU decomposition of the Pascal matrix.
    L_{i,k} = C(i, k) -/
def pascalLowerTriangular (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i k => i.val.choose k.val

/-- The upper triangular factor U in the LU decomposition of the Pascal matrix.
    U_{k,j} = C(j, k) -/
def pascalUpperTriangular (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun k j => j.val.choose k.val

end AlgebraicCombinatorics.CauchyBinet
