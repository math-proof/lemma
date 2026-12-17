module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.LSeries.Artin
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Representation


/--
[artinEulerProductOfLocalData_eq_of_hasProd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/Artin.lean)
-/
@[path]
private lemma main
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  {ρ : Representation ℂ G V}
  {l_data : Nat.Primes → ArtinLocalDatum G}
  {s z : ℂ}
-- given
  (h : HasArtinEulerProduct ρ l_data s z) :
-- imply
  artinEulerProductOfLocalData ρ l_data s = z :=
-- proof
  h.tprod_eq

/--
[artinLocalFactorRaw_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/Artin.lean)
-/
@[path]
private lemma artinLocalFactorRaw_zero_aux
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  {ρ : Representation ℂ G V}
  {p : Nat.Primes}
  {d : ArtinLocalDatum G} :
-- imply
  artinLocalFactorRaw ρ p d 0 =
    (LinearMap.det (LinearMap.id -
    (Representation.quotientToInvariants
    (ρ.comp d.decomposition.subtype : Representation ℂ d.decomposition V)
    d.inertia) d.frobenius))⁻¹ := by
-- proof
  simp [artinLocalFactorRaw, artinLocalDenominator]

/--
[artinLocalFactorRaw_eq_zero_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/Artin.lean)
-/
@[path]
private lemma artinLocalFactorRaw_eq_zero_iff_aux
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
-- given
  (ρ : Representation ℂ G V)
  (p : Nat.Primes)
  (d : ArtinLocalDatum G)
  (s : ℂ) :
-- imply
  artinLocalFactorRaw ρ p d s = 0 ↔ ¬ArtinLocalFactorRegular ρ p d s := by
-- proof
  simp [artinLocalFactorRaw, ArtinLocalFactorRegular]

/--
[artinLocalFactorRaw_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/Artin.lean)
-/
@[path]
private lemma artinLocalFactorRaw_ne_zero_aux
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  {ρ : Representation ℂ G V}
  {p : Nat.Primes}
  {d : ArtinLocalDatum G}
  {s : ℂ}
-- given
  (h : ArtinLocalFactorRegular ρ p d s) :
-- imply
  artinLocalFactorRaw ρ p d s ≠ 0 := by
-- proof
  intro hzero
  exact (artinLocalFactorRaw_eq_zero_iff_aux ρ p d s).mp hzero h

/--
[artinLocalFactorRaw_of_action_eq_id_general](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/Artin.lean)
-/
@[path]
private lemma artinLocalFactorRaw_of_action_eq_id_general_aux
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  {ρ : Representation ℂ G V}
  {p : Nat.Primes}
  {d : ArtinLocalDatum G}
  {s : ℂ}
-- given
  (h_act : (Representation.quotientToInvariants (ρ.comp d.decomposition.subtype : Representation ℂ d.decomposition V) d.inertia) d.frobenius = LinearMap.id) :
-- imply
  artinLocalFactorRaw ρ p d s =
    Inv.inv ((1 - (p.1 : ℂ) ^ (-s : ℂ)) ^ Module.finrank ℂ (invariants
    ((ρ.comp d.decomposition.subtype : Representation ℂ d.decomposition V).comp d.inertia.subtype))) := by
-- proof
  rw [artinLocalFactorRaw, artinLocalDenominator, h_act]
  let W := invariants
    ((ρ.comp d.decomposition.subtype : Representation ℂ d.decomposition V).comp d.inertia.subtype)
  have hlin : (LinearMap.id : W →ₗ[ℂ] W) - (p.1 : ℂ) ^ (-s : ℂ) • LinearMap.id =
      (1 - (p.1 : ℂ) ^ (-s : ℂ)) • LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change x.1 - (p.1 : ℂ) ^ (-s : ℂ) • x.1 =
      (1 - (p.1 : ℂ) ^ (-s : ℂ)) • x.1
    rw [sub_smul, one_smul]
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one]

/--
[artinLocalFactorRaw_of_action_eq_id](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/Artin.lean)
-/
@[path]
private lemma artinLocalFactorRaw_of_action_eq_id_aux
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  {ρ : Representation ℂ G V}
  {p : Nat.Primes}
  {d : ArtinLocalDatum G}
  {s : ℂ}
-- given
  (h_act : (Representation.quotientToInvariants (ρ.comp d.decomposition.subtype : Representation ℂ d.decomposition V) d.inertia) d.frobenius = LinearMap.id)
  (h_dim : Module.finrank ℂ (invariants ((ρ.comp d.decomposition.subtype : Representation ℂ d.decomposition V).comp d.inertia.subtype)) = 1) :
-- imply
  artinLocalFactorRaw ρ p d s = (1 - (p.1 : ℂ) ^ (-s : ℂ))⁻¹ := by
-- proof
  rw [artinLocalFactorRaw_of_action_eq_id_general_aux h_act, h_dim, pow_one]

/--
[HasNonzeroArtinEulerProduct.hasArtinEulerProduct](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/Artin.lean)
-/
@[path]
private lemma hasNonzeroArtinEulerProduct_hasArtinEulerProduct_aux
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  {ρ : Representation ℂ G V}
  {l_data : Nat.Primes → ArtinLocalDatum G}
  {s z : ℂ}
-- given
  (h : HasNonzeroArtinEulerProduct ρ l_data s z) :
-- imply
  HasArtinEulerProduct ρ l_data s z :=
-- proof
  h.1

/--
[HasNonzeroArtinEulerProduct.ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/Artin.lean)
-/
@[path]
private lemma hasNonzeroArtinEulerProduct_ne_zero_aux
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  {ρ : Representation ℂ G V}
  {l_data : Nat.Primes → ArtinLocalDatum G}
  {s z : ℂ}
-- given
  (h : HasNonzeroArtinEulerProduct ρ l_data s z) :
-- imply
  z ≠ 0 :=
-- proof
  h.2

/--
[artinEulerProductOfLocalData_eq_of_hasNonzeroProd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/Artin.lean)
-/
@[path]
private lemma artinEulerProductOfLocalData_eq_of_hasNonzeroProd_aux
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  {ρ : Representation ℂ G V}
  {l_data : Nat.Primes → ArtinLocalDatum G}
  {s z : ℂ}
-- given
  (h : HasNonzeroArtinEulerProduct ρ l_data s z) :
-- imply
  artinEulerProductOfLocalData ρ l_data s = z :=
-- proof
  h.1.tprod_eq

/--
[HasNonzeroArtinEulerProduct.localFactorRegular](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LSeries/Artin.lean)
-/
@[path]
private lemma hasNonzeroArtinEulerProduct_localFactorRegular_aux
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  {ρ : Representation ℂ G V}
  {l_data : Nat.Primes → ArtinLocalDatum G}
  {s z : ℂ}
  {p : Nat.Primes}
-- given
  (h : HasNonzeroArtinEulerProduct ρ l_data s z) :
-- imply
  ArtinLocalFactorRegular ρ p (l_data p) s := by
-- proof
  by_contra hp
  have hfactor : artinLocalFactorRaw ρ p (l_data p) s = 0 :=
    (artinLocalFactorRaw_eq_zero_iff_aux ρ p (l_data p) s).2 hp
  have hzero : HasProd (fun q => artinLocalFactorRaw ρ q (l_data q) s) 0 :=
    hasProd_zero_of_exists_eq_zero ⟨p, hfactor⟩
  exact h.2 (h.1.unique hzero)


public abbrev Representation.artinEulerProductOfLocalData_eq_of_hasProd
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  {ρ : Representation ℂ G V}
  {localData : Nat.Primes → ArtinLocalDatum G}
  {s z : ℂ}
  (h : HasArtinEulerProduct ρ localData s z) :
  artinEulerProductOfLocalData ρ localData s = z :=
  main h

public abbrev Representation.artinLocalFactorRaw_zero
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  {ρ : Representation ℂ G V}
  {p : Nat.Primes}
  {d : ArtinLocalDatum G} :
  artinLocalFactorRaw ρ p d 0 =
    (LinearMap.det (LinearMap.id -
    (Representation.quotientToInvariants
    (ρ.comp d.decomposition.subtype : Representation ℂ d.decomposition V)
    d.inertia) d.frobenius))⁻¹ :=
  artinLocalFactorRaw_zero_aux

public abbrev Representation.artinLocalFactorRaw_eq_zero_iff
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  (ρ : Representation ℂ G V)
  (p : Nat.Primes)
  (d : ArtinLocalDatum G)
  (s : ℂ) :
  artinLocalFactorRaw ρ p d s = 0 ↔ ¬ArtinLocalFactorRegular ρ p d s :=
  artinLocalFactorRaw_eq_zero_iff_aux ρ p d s

public abbrev Representation.artinLocalFactorRaw_ne_zero
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  {ρ : Representation ℂ G V}
  {p : Nat.Primes}
  {d : ArtinLocalDatum G}
  {s : ℂ}
  (h : ArtinLocalFactorRegular ρ p d s) :
  artinLocalFactorRaw ρ p d s ≠ 0 :=
  artinLocalFactorRaw_ne_zero_aux h

public abbrev Representation.artinLocalFactorRaw_of_action_eq_id_general
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  {ρ : Representation ℂ G V}
  {p : Nat.Primes}
  {d : ArtinLocalDatum G}
  {s : ℂ}
  (hact : (Representation.quotientToInvariants (ρ.comp d.decomposition.subtype : Representation ℂ d.decomposition V) d.inertia) d.frobenius = LinearMap.id) :
  artinLocalFactorRaw ρ p d s =
    Inv.inv ((1 - (p.1 : ℂ) ^ (-s : ℂ)) ^ Module.finrank ℂ (invariants
    ((ρ.comp d.decomposition.subtype : Representation ℂ d.decomposition V).comp d.inertia.subtype))) :=
  artinLocalFactorRaw_of_action_eq_id_general_aux hact

public abbrev Representation.artinLocalFactorRaw_of_action_eq_id
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  {ρ : Representation ℂ G V}
  {p : Nat.Primes}
  {d : ArtinLocalDatum G}
  {s : ℂ}
  (hact : (Representation.quotientToInvariants (ρ.comp d.decomposition.subtype : Representation ℂ d.decomposition V) d.inertia) d.frobenius = LinearMap.id)
  (hdim : Module.finrank ℂ (invariants ((ρ.comp d.decomposition.subtype : Representation ℂ d.decomposition V).comp d.inertia.subtype)) = 1) :
  artinLocalFactorRaw ρ p d s = (1 - (p.1 : ℂ) ^ (-s : ℂ))⁻¹ :=
  artinLocalFactorRaw_of_action_eq_id_aux hact hdim

public abbrev HasNonzeroArtinEulerProduct.hasArtinEulerProduct
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  {ρ : Representation ℂ G V}
  {localData : Nat.Primes → ArtinLocalDatum G}
  {s z : ℂ}
  (h : HasNonzeroArtinEulerProduct ρ localData s z) :
  HasArtinEulerProduct ρ localData s z :=
  hasNonzeroArtinEulerProduct_hasArtinEulerProduct_aux h

public abbrev Representation.HasNonzeroArtinEulerProduct.ne_zero
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  {ρ : Representation ℂ G V}
  {localData : Nat.Primes → ArtinLocalDatum G}
  {s z : ℂ}
  (h : HasNonzeroArtinEulerProduct ρ localData s z) :
  z ≠ 0 :=
  hasNonzeroArtinEulerProduct_ne_zero_aux h

public abbrev Representation.artinEulerProductOfLocalData_eq_of_hasNonzeroProd
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  {ρ : Representation ℂ G V}
  {localData : Nat.Primes → ArtinLocalDatum G}
  {s z : ℂ}
  (h : HasNonzeroArtinEulerProduct ρ localData s z) :
  artinEulerProductOfLocalData ρ localData s = z :=
  artinEulerProductOfLocalData_eq_of_hasNonzeroProd_aux h

public abbrev Representation.HasNonzeroArtinEulerProduct.localFactorRegular
  {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
  {ρ : Representation ℂ G V}
  {localData : Nat.Primes → ArtinLocalDatum G}
  {s z : ℂ}
  {p : Nat.Primes}
  (h : HasNonzeroArtinEulerProduct ρ localData s z) :
  ArtinLocalFactorRegular ρ p (localData p) s :=
  hasNonzeroArtinEulerProduct_localFactorRegular_aux h


-- created on 2026-10-20
-- updated on 2026-12-17
