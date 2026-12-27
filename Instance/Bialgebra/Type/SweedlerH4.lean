module
public import Instance.SweedlerHopfInstance.SweedlerH4BialgebraLemmas
public import Instance.Coalgebra.Type.SweedlerH4
@[expose] public section


namespace SweedlerH4

section

variable {k : Type*} [Field k]

noncomputable instance instBialgebra : Bialgebra k (SweedlerH4 k) :=
  Bialgebra.mk' k (SweedlerH4 k)
    (by simpa [counit_is] using counitLM_one (k := k))
    (fun {a b} => by simpa [counit_is] using counitLM_mul_local a b)
    (by simpa [comul_is, Algebra.TensorProduct.one_def, e_zero_eq_one] using comulLM_one (k := k))
    (fun {a b} => by simpa [comul_is] using comulLM_mul_local a b)

end

end SweedlerH4
