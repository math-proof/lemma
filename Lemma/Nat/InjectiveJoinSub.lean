module
public import Theorem.v1.Atlas.Buildings.code.SphericalBuilding.GLnApartmentIsoUnconditional
open GLnBuilding
public section


/--
[joinSub_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/GLnApartmentIsoUnconditional.lean)
-/
@[path]
private lemma main
  [Field k]
  {n : ℕ}
  {F : Frame k n} :
-- imply
  Function.Injective (joinSub F) :=
-- proof
  GLnBuilding.joinSub_injective F

/--
[joinSub_isCompatible](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/GLnApartmentIsoUnconditional.lean)
-/
@[path]
private lemma joinSub_isCompatible_eq_aux
  [Field k]
  {n : ℕ}
  {F : Frame k n}
  {S : Finset (Fin n)} :
-- imply
  F.IsCompatible k n (joinSub F S) :=
-- proof
  GLnBuilding.joinSub_isCompatible F S

/--
[extractFinset_of_joinSub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/GLnApartmentIsoUnconditional.lean)
-/
@[path]
private lemma extractFinset_of_joinSub_eq_aux
  [Field k]
  {n : ℕ}
  {F : Frame k n}
  {S : Finset (Fin n)} :
-- imply
  extractFinset k n F (joinSub F S) = S :=
-- proof
  GLnBuilding.extractFinset_of_joinSub F S

/--
[joinSub_extractFinset](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/GLnApartmentIsoUnconditional.lean)
-/
@[path]
private lemma joinSub_extractFinset_eq_aux
  [Field k]
  {n : ℕ}
  {F : Frame k n}
  {V : Submodule k (Vec k n)}
-- given
  (h : F.IsCompatible k n V) :
-- imply
  joinSub F (extractFinset k n F V) = V :=
-- proof
  GLnBuilding.joinSub_extractFinset F V h


lemma joinSub_injective_eq
  [Field k]
  {n : ℕ}
  {F : Frame k n} :
-- imply
  Function.Injective (joinSub F) :=
-- proof
  main


lemma joinSub_isCompatible_eq
  [Field k]
  {n : ℕ}
  {F : Frame k n}
  {S : Finset (Fin n)} :
-- imply
  F.IsCompatible k n (joinSub F S) :=
-- proof
  joinSub_isCompatible_eq_aux


lemma extractFinset_of_joinSub_eq
  [Field k]
  {n : ℕ}
  {F : Frame k n}
  {S : Finset (Fin n)} :
-- imply
  extractFinset k n F (joinSub F S) = S :=
-- proof
  extractFinset_of_joinSub_eq_aux


lemma joinSub_extractFinset_eq
  [Field k]
  {n : ℕ}
  {F : Frame k n}
  {V : Submodule k (Vec k n)}
-- given
  (h : F.IsCompatible k n V) :
-- imply
  joinSub F (extractFinset k n F V) = V :=
-- proof
  joinSub_extractFinset_eq_aux h


-- created on 2026-10-24
