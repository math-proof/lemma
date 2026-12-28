module
public import Instance.Coalgebra.Type.Type
@[expose] public section
open Coalgebra HopfAlgebra
open scoped TensorProduct


namespace TaftAlgebraType

variable (k : Type*) [Field k] (n : ℕ) [NeZero n] (q : k) [Fact (q ^ n = 1)]

local notation "A" => TaftAlgebraType n q k

variable [TaftHopfData k n q]

/-- The Taft algebra is a bialgebra over `k`, built from compatible algebra and coalgebra
structures. -/
noncomputable instance taftBialgebra [TaftHopfData k n q] :
    Bialgebra k A :=
  Bialgebra.mk' k A
    (show taftCounitLM k n q (1 : A) = 1 from taft_counit_one k n q)
    (fun {a b} => show taftCounitLM k n q (a * b) = taftCounitLM k n q a * taftCounitLM k n q b
      from taft_counit_mul k n q a b)
    (show taftComulLM k n q (1 : A) = 1 from taft_comul_one k n q)
    (fun {a b} => show taftComulLM k n q (a * b) = taftComulLM k n q a * taftComulLM k n q b
      from taft_comul_mul k n q a b)

end TaftAlgebraType
