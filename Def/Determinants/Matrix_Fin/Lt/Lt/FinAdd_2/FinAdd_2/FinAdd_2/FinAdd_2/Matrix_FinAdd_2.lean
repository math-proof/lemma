module
public import Def.Data.Fin.SkipTwo
@[expose] public section


/-- Submatrix removing two rows (p, q with p < q) and two columns (u, v with u < v).
    This is the submatrix sub_{[n]\{p,q}}^{[n]\{u,v}} A in the source notation. -/
def AlgebraicCombinatorics.Determinants.submatrixRemove2 {R : Type*} [CommRing R]
    {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (p q : Fin (m + 2)) (u v : Fin (m + 2)) (hpq : p < q) (huv : u < v) :
    Matrix (Fin m) (Fin m) R :=
  A.submatrix (Fin.skipTwo p q hpq) (Fin.skipTwo u v huv)
