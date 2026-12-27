module
public import Def.v1.Atlas.NumberTheoryI.code.GaloisExtensions.Part3
@[expose] public section


noncomputable abbrev artinSymbol {B : Type*} [CommRing B] (G : Type*) [Group G] [MulSemiringAction G B]
    (Q : Ideal B) (q : ℕ)
    (hexists : ∃! σ : G, IsFrobeniusElement G σ Q q) : G :=
  frobeniusElement G Q q hexists
