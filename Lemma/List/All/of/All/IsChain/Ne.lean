module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.Buildings.code.ChamberComplex.Folding.Part3
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open ChamberComplex Folding Folding.ReversibleFolding Folding.ReversibleFolding.WallReflection
open scoped Classical


/--
[List.chain_forall_of_head](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
@[path]
private lemma main
  [DecidableEq V]
  {R : α → α → Prop}
  {P : α → Prop}
  {l : List α}
-- given
  (h_ne : l ≠ [])
  (h_chain : l.IsChain R)
  (h_head : P (l.head h_ne))
  (h_prop : ∀ a b, R a b → P a → P b) :
-- imply
  ∀ x ∈ l, P x := by
-- proof
  induction l with
  | nil => exact absurd rfl h_ne
  | cons a tl ih =>
    intro x hx
    rw [List.mem_cons] at hx
    obtain rfl | hx := hx
    · exact h_head
    · cases tl with
      | nil =>
        simp at hx
      | cons b rest =>
        rw [List.isChain_cons] at h_chain
        obtain ⟨hrel, hchain_tl⟩ := h_chain
        exact ih (List.cons_ne_nil b rest) hchain_tl
          (h_prop a b (hrel b rfl) h_head) x hx

/--
[fixed_or_moved](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
@[path]
private lemma fixed_or_moved_aux
  [DecidableEq V]
  {X : ChamberComplex V}
  {f : Folding X}
  {C : Finset V}
-- given
  (h_C : X.toSimplicialComplex.IsMaximal C) :
-- imply
  C ∈ f.fixedChambers ∨ C ∈ f.movedChambers := by
-- proof
  if h : C.image f.morph.toFun = C then
    exact Or.inl ⟨h_C, h⟩
  else
    exact Or.inr ⟨h_C, h⟩

/--
[image_is_fixed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
@[path]
private lemma image_is_fixed_aux
  [DecidableEq V]
  {X : ChamberComplex V}
  {f : Folding X}
  {C : Finset V}
-- given
  (h_C : X.toSimplicialComplex.IsMaximal C) :
-- imply
  C.image f.morph.toFun ∈ f.fixedChambers := by
-- proof
  refine ⟨f.chamberMap C h_C, ?_⟩
  ext v; simp only [Finset.mem_image]; constructor
  ·
    rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, (f.idempotent u).symm⟩
  ·
    rintro ⟨w, hw, rfl⟩
    exact ⟨f.morph.toFun w, ⟨w, hw, rfl⟩, f.idempotent w⟩

/--
[fixes_pointwise](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
@[path]
private lemma fixes_pointwise_aux
  [DecidableEq V]
  {X : ChamberComplex V}
  {f : Folding X}
  {C : Finset V}
-- given
  (h_fC : C.image f.morph.toFun = C) :
-- imply
  ∀ v ∈ C, f.morph.toFun v = v := by
-- proof
  intro v hv; rw [← h_fC] at hv
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
  exact f.idempotent u

/--
[fold_adj_to_self](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
@[path]
private lemma fold_adj_to_self_aux
  [DecidableEq V]
  {X : ChamberComplex V}
  {f : Folding X}
  {C D : Finset V}
-- given
  (h_thin : X.IsThin)
  (h_adj : X.toSimplicialComplex.Adjacent C D)
  (h_fC : C.image f.morph.toFun = C)
  (h_fD : D.image f.morph.toFun ≠ D) :
-- imply
  D.image f.morph.toFun = C := by
-- proof
  obtain ⟨hCmax, hDmax, hne, F, hFC, hFD⟩ := h_adj
  have hfix := fixes_pointwise_aux h_fC
  have hfF : F.image f.morph.toFun = F := by
    ext v; simp only [Finset.mem_image]; constructor
    ·
      rintro ⟨w, hw, rfl⟩
      rwa [hfix w (hFC.1.2.2 hw)]
    ·
      intro hv
      exact ⟨v, hv, hfix v (hFC.1.2.2 hv)⟩
  have hfFfD := f.preservesFacets F D hFD
  rw [hfF] at hfFfD
  have hfDmax := f.chamberMap D hDmax
  obtain ⟨D', ⟨_, _, _⟩, hD'uniq⟩ := h_thin F C hFC hCmax
  have hD'D : D = D' := hD'uniq D ⟨hne.symm, hFD, hDmax⟩
  by_contra hfD_ne_C
  have : D.image f.morph.toFun = D' :=
    hD'uniq (D.image f.morph.toFun) ⟨hfD_ne_C, hfFfD, hfDmax⟩
  rw [← hD'D] at this; exact h_fD this

/--
[halves_disjoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
@[path]
private lemma halves_disjoint_aux
  [DecidableEq V]
  {X : ChamberComplex V}
  {r_f : ReversibleFolding X}
  {C : Finset V} :
-- imply
  ¬(C ∈ r_f.f.fixedChambers ∧ C ∈ r_f.g.fixedChambers) := by
-- proof
  intro ⟨hf, hg⟩
  have : C ∈ r_f.g.movedChambers := r_f.complementary_fixed ▸ hf
  exact this.2 hg.2

/--
[reflection_involutive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
@[path]
private lemma reflection_involutive_aux
  [DecidableEq V]
  {X : ChamberComplex V}
  {r_f : ReversibleFolding X}
-- given
  (h_fg : ∀ v, r_f.f.morph.toFun v = v → r_f.f.morph.toFun (r_f.g.morph.toFun v) = v)
  (h_gf : ∀ v, r_f.g.morph.toFun v = v → r_f.g.morph.toFun (r_f.f.morph.toFun v) = v)
  (h_cover : ∀ v, r_f.f.morph.toFun v = v ∨ r_f.g.morph.toFun v = v) :
-- imply
  ∀ v, reflectionFun r_f (reflectionFun r_f v) = v := by
-- proof
  intro v; simp only [reflectionFun]
  obtain hfv | hgv :=
    h_cover v
  ·
    simp [hfv]
    if hgv' : r_f.f.morph.toFun (r_f.g.morph.toFun v) = r_f.g.morph.toFun v then
      have : r_f.g.morph.toFun v = v := by
        have h1 := h_fg v hfv
        rwa [hgv'] at h1
      simp [this, hfv]
    else
      simp [hgv']
      exact h_fg v hfv
  ·
    if hfv : r_f.f.morph.toFun v = v then
      simp [hfv, hgv]
    else
      simp [hfv, show r_f.f.morph.toFun (r_f.f.morph.toFun v) = r_f.f.morph.toFun v from
        r_f.f.idempotent v]
      exact h_gf v hgv

/--
[refl_involutive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
@[path]
private lemma refl_involutive_aux
  [DecidableEq V]
  {X : ChamberComplex V}
  {s : WallReflection X} :
-- imply
  ∀ v, s.refl (s.refl v) = v :=
-- proof
  reflection_involutive_aux s.fg_id s.gf_id s.cover

/--
[refl_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
@[path]
private lemma refl_injective_aux
  [DecidableEq V]
  {X : ChamberComplex V}
  {s : WallReflection X} :
-- imply
  Function.Injective s.refl := by
-- proof
  intro a b hab
  have := congr_arg s.refl hab
  rwa [refl_involutive_aux (s := s) a, refl_involutive_aux (s := s) b] at this

/--
[refl_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
@[path]
private lemma refl_surjective_aux
  [DecidableEq V]
  {X : ChamberComplex V}
  {s : WallReflection X} :
-- imply
  Function.Surjective s.refl :=
-- proof
  fun b => ⟨s.refl b, refl_involutive_aux (s := s) b⟩

/--
[refl_bijective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
@[path]
private lemma refl_bijective_aux
  [DecidableEq V]
  {X : ChamberComplex V}
  {s : WallReflection X} :
-- imply
  Function.Bijective s.refl :=
-- proof
  ⟨refl_injective_aux (s := s), refl_surjective_aux (s := s)⟩

/--
[thin_implies_atMostTwo](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
@[path]
private lemma thin_implies_atMostTwo_aux
  [DecidableEq V]
  {X : ChamberComplex V}
-- given
  (h_thin : X.IsThin) :
-- imply
  SimplicialComplex.AtMostTwoChambers X.toSimplicialComplex := by
-- proof
  intro F C D E hFC hCmax hFD hDmax hDne hFE hEmax hEne
  obtain ⟨D', ⟨_, _, _⟩, hD'uniq⟩ := h_thin F C hFC hCmax
  have hD_eq : D = D' := hD'uniq D ⟨hDne, hFD, hDmax⟩
  have hE_eq : E = D' := hD'uniq E ⟨hEne, hFE, hEmax⟩
  rw [hD_eq, hE_eq]



/--
[List.chain_forall_of_head](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
public abbrev List.chain_forall_of_head
  [DecidableEq V]
  {R : α → α → Prop}
  {P : α → Prop}
  {l : List α}
-- given
  (hne : l ≠ [])
  (hchain : l.IsChain R)
  (hhead : P (l.head hne))
  (hprop : ∀ a b, R a b → P a → P b) :
-- imply
  ∀ x ∈ l, P x := main (V := V) hne hchain hhead hprop

/--
[fixed_or_moved](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
public abbrev Folding.fixed_or_moved
  [DecidableEq V]
  {X : ChamberComplex V}
  {f : Folding X}
  {C : Finset V}
-- given
  (hC : X.toSimplicialComplex.IsMaximal C) :
-- imply
  C ∈ f.fixedChambers ∨ C ∈ f.movedChambers := fixed_or_moved_aux hC

/--
[image_is_fixed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
public abbrev Folding.image_is_fixed
  [DecidableEq V]
  {X : ChamberComplex V}
  {f : Folding X}
  {C : Finset V}
-- given
  (hC : X.toSimplicialComplex.IsMaximal C) :
-- imply
  C.image f.morph.toFun ∈ f.fixedChambers := image_is_fixed_aux hC

/--
[fixes_pointwise](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
public abbrev Folding.fixes_pointwise
  [DecidableEq V]
  {X : ChamberComplex V}
  {f : Folding X}
  {C : Finset V}
-- given
  (hfC : C.image f.morph.toFun = C) :
-- imply
  ∀ v ∈ C, f.morph.toFun v = v := fixes_pointwise_aux hfC

/--
[fold_adj_to_self](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
public abbrev Folding.fold_adj_to_self
  [DecidableEq V]
  {X : ChamberComplex V}
  {f : Folding X}
  {C D : Finset V}
-- given
  (hThin : X.IsThin)
  (hadj : X.toSimplicialComplex.Adjacent C D)
  (hfC : C.image f.morph.toFun = C)
  (hfD : D.image f.morph.toFun ≠ D) :
-- imply
  D.image f.morph.toFun = C := fold_adj_to_self_aux hThin hadj hfC hfD

/--
[halves_disjoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
public abbrev Folding.ReversibleFolding.halves_disjoint
  [DecidableEq V]
  {X : ChamberComplex V}
  {rf : ReversibleFolding X}
  {C : Finset V} :
-- imply
  ¬(C ∈ rf.f.fixedChambers ∧ C ∈ rf.g.fixedChambers) := halves_disjoint_aux

/--
[reflection_involutive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
public abbrev ChamberComplex.reflection_involutive
  [DecidableEq V]
  {X : ChamberComplex V}
  {rf : ReversibleFolding X}
-- given
  (hfg : ∀ v, rf.f.morph.toFun v = v → rf.f.morph.toFun (rf.g.morph.toFun v) = v)
  (hgf : ∀ v, rf.g.morph.toFun v = v → rf.g.morph.toFun (rf.f.morph.toFun v) = v)
  (hcover : ∀ v, rf.f.morph.toFun v = v ∨ rf.g.morph.toFun v = v) :
-- imply
  ∀ v, reflectionFun rf (reflectionFun rf v) = v := reflection_involutive_aux hfg hgf hcover

/--
[refl_involutive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
public abbrev Folding.ReversibleFolding.WallReflection.refl_involutive
  [DecidableEq V]
  {X : ChamberComplex V}
  {s : WallReflection X} :
-- imply
  ∀ v, s.refl (s.refl v) = v := refl_involutive_aux

/--
[refl_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
public abbrev Folding.ReversibleFolding.WallReflection.refl_injective
  [DecidableEq V]
  {X : ChamberComplex V}
  {s : WallReflection X} :
-- imply
  Function.Injective s.refl := refl_injective_aux

/--
[refl_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
public abbrev Folding.ReversibleFolding.WallReflection.refl_surjective
  [DecidableEq V]
  {X : ChamberComplex V}
  {s : WallReflection X} :
-- imply
  Function.Surjective s.refl := refl_surjective_aux

/--
[refl_bijective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
public abbrev Folding.ReversibleFolding.WallReflection.refl_bijective
  [DecidableEq V]
  {X : ChamberComplex V}
  {s : WallReflection X} :
-- imply
  Function.Bijective s.refl := refl_bijective_aux

/--
[thin_implies_atMostTwo](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/Folding.lean)
-/
public abbrev ChamberComplex.thin_implies_atMostTwo
  [DecidableEq V]
  {X : ChamberComplex V}
-- given
  (hThin : X.IsThin) :
-- imply
  SimplicialComplex.AtMostTwoChambers X.toSimplicialComplex := thin_implies_atMostTwo_aux hThin


-- created on 2026-10-23
-- updated on 2026-12-17
