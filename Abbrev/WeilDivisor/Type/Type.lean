module
public import Abbrev.v1.Atlas.AlgebraicGeometryI.code.WeilDivisor
@[expose] public section


namespace WeilDivisor

/-- For a Dedekind domain, the Weil divisor group is the free abelian group on
the height-one primes. -/
abbrev DedekindGroup (R : Type*) [CommRing R] :=
  WeilDivisor.Group (IsDedekindDomain.HeightOneSpectrum R)

end WeilDivisor
