module
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[ringKrullDim_le_of_integral](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Ideal/IntegralKrullDim.lean)
-/
@[path]
private lemma main
  [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B] :
-- imply
  ringKrullDim B ≤ ringKrullDim A :=
-- proof
  Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B))
    (fun _ _ h => Ideal.IsIntegral.under_lt_under h)

/--
[ringKrullDim_le_of_integral](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Ideal/IntegralKrullDim.lean)
-/
public abbrev ringKrullDim_le_of_integral := @_root_.main


-- created on 2026-10-20
-- updated on 2026-12-26
