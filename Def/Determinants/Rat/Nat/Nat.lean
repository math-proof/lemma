module
public import Def.Determinants.Rat.Nat
@[expose] public section


namespace AlgebraicCombinatorics.Determinants

/-- Helper to compute the LHS of the generalized Desnanot-Jacobi Cauchy identity.
    For n ≥ 0 and offset ≥ n + 4:
    LHS = N_{n+4} / D_{n+4,offset} -/
def desnanot_jacobi_cauchy_gen_lhs (n offset : ℕ) : ℚ :=
  evalNumeratorQ (n + 4) / genDenom (n + 4) offset

/-- Helper to compute the RHS of the generalized Desnanot-Jacobi Cauchy identity.
    For n ≥ 0 and offset ≥ n + 4:
    RHS = (N_{n+3}² / (D_{n+3,off+2} * D_{n+3,off}) - N_{n+3}² / D_{n+3,off+1}²) * D_{n+2,off+2} / N_{n+2}
    
    This is derived from Desnanot-Jacobi:
      det(A) · det(inner) = det(A₀₀) · det(A_LL) - det(A₀L)²
    where:
      - det(A) = N_{n+4} / D_{n+4,off}
      - det(inner) = N_{n+2} / D_{n+2,off+2}
      - det(A₀₀) = N_{n+3} / D_{n+3,off+2}
      - det(A_LL) = N_{n+3} / D_{n+3,off}
      - det(A₀L) = N_{n+3} / D_{n+3,off+1} -/
def desnanot_jacobi_cauchy_gen_rhs (n offset : ℕ) : ℚ :=
  let N_inner := evalNumeratorQ (n + 2)
  let N_sub := evalNumeratorQ (n + 3)
  let D_inner := genDenom (n + 2) (offset + 2)
  let D₀₀ := genDenom (n + 3) (offset + 2)
  let D_LL := genDenom (n + 3) offset
  let D₀L := genDenom (n + 3) (offset + 1)
  (N_sub^2 / (D₀₀ * D_LL) - N_sub^2 / D₀L^2) * D_inner / N_inner

end AlgebraicCombinatorics.Determinants
