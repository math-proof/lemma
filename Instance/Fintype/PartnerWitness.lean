module
public import Def.v1.Atlas.AnAlgorithmistsToolkit.code.Matchings.Part6
@[expose] public section


namespace Matchings.PartialMatching

section

variable {n : ℕ} {G : BipartiteGraph n} (M : PartialMatching G)

instance partnerWitnessFintype {n : ℕ} : Fintype (PartnerWitness n) :=
  Fintype.ofEquiv _ (partnerWitnessEquiv n).symm

end

end Matchings.PartialMatching
