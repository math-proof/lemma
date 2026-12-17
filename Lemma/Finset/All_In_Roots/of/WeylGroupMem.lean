module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.Buildings.code.Reflection.FiniteReflectionGroups.Theorems
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.TypeStar
public import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Set FiniteReflectionGroups
open scoped InnerProductSpace


/--
[RootSystem.weylGroupMem_maps_roots](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/FiniteReflectionGroups/Theorems.lean)
-/
@[path]
private lemma main
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {Φ : RootSystem E}
  {g : E → E}
-- given
  (h : Φ.WeylGroupMem g) :
-- imply
  ∀ β ∈ Φ.roots, g β ∈ Φ.roots :=
-- proof
  RootSystem.WeylGroupMem.recOn h
    (motive := fun f _ => ∀ β ∈ Φ.roots, f β ∈ Φ.roots)
    (fun _ hβ => hβ)
    (fun α hα β hβ => Φ.reflection_closed α hα β hβ)
    (fun _ _ _ _ ihf ihg β hβ => ihf _ (ihg β hβ))

@[path]
private lemma foldr_refl_comp_eq_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {l₁ l₂ : List E}
  {x : E} :
-- imply
  (l₁.foldr (fun a f => linearReflection a ∘ f) _root_.id) ((l₂.foldr (fun a f => linearReflection a ∘ f) _root_.id) x) = ((l₁ ++ l₂).foldr (fun a f => linearReflection a ∘ f) _root_.id) x := by
-- proof
  induction l₁ with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldr_cons, Function.comp_apply, List.cons_append]; exact congr_arg _ ih

@[path]
private lemma weylGroupMem_is_composition_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {Φ : RootSystem E}
  {g : E → E}
-- given
  (h : Φ.WeylGroupMem g) :
-- imply
  ∃ αs : List E, (∀ a ∈ αs, a ∈ Φ.roots) ∧ g = αs.foldr (fun a f => linearReflection a ∘ f) _root_.id := by
-- proof
  guard_hyp h : Φ.WeylGroupMem g
  induction h with
  | id => exact ⟨[], by simp, rfl⟩
  | gen α hα =>
    refine ⟨[α], fun a ha => ?_, by simp⟩
    simp at ha; subst ha; exact hα
  | comp f g _ _ ihf ihg =>
    obtain ⟨l₁, h₁, rfl⟩ := ihf
    obtain ⟨l₂, h₂, rfl⟩ := ihg
    refine ⟨l₁ ++ l₂, fun a ha => ?_, ?_⟩
    ·
      obtain h | h := List.mem_append.mp ha
      · exact h₁ a h
      · exact h₂ a h
    ·
      ext x
      simp only [Function.comp_apply]
      exact foldr_refl_comp_eq_path (l₁ := l₁) (l₂ := l₂) (x := x)

@[path]
private lemma foldr_refl_is_linear_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {l : List E} :
-- imply
  ∃ L : E →ₗ[ℝ] E, ∀ v, L v = (l.foldr (fun a f => linearReflection a ∘ f) _root_.id) v := by
-- proof
  induction l with
  | nil => exact ⟨LinearMap.id, fun v => rfl⟩
  | cons a as ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨(linearReflectionLM a).comp L, fun v => ?_⟩
    simp only [LinearMap.comp_apply, linearReflectionLM_apply, List.foldr_cons,
      Function.comp_apply]
    rw [← hL]

@[path]
private lemma foldr_refl_eq_of_agree_on_roots_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {l₁ l₂ : List E}
  {S : Set E}
-- given
  (h_s : Submodule.span ℝ S = ⊤)
  (h : ∀ x ∈ S, (l₁.foldr (fun a f => linearReflection a ∘ f) _root_.id) x = (l₂.foldr (fun a f => linearReflection a ∘ f) _root_.id) x) :
-- imply
  (l₁.foldr (fun a f => linearReflection a ∘ f) _root_.id) = (l₂.foldr (fun a f => linearReflection a ∘ f) _root_.id) := by
-- proof
  obtain ⟨L₁, hL₁⟩ := foldr_refl_is_linear_path (l := l₁)
  obtain ⟨L₂, hL₂⟩ := foldr_refl_is_linear_path (l := l₂)
  have hLeq : L₁ = L₂ := by
    apply LinearMap.ext_on h_s
    intro x hx
    rw [hL₁, hL₂]
    exact h x hx
  ext v
  rw [← hL₁ v, ← hL₂ v, hLeq]

@[path]
private lemma restrictToRoots_val_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {Φ : RootSystem E}
  {g : E → E}
  {β : ↥Φ.roots}
-- given
  (h : Φ.WeylGroupMem g) :
-- imply
  (restrictToRoots Φ g β).val = g β.val := by
-- proof
  simp only [restrictToRoots]
  rw [dite_eq_left (main h β.val β.prop)]

@[path]
private lemma linearReflection_self_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {α : E}
-- given
  (h₀ : α ≠ 0) :
-- imply
  linearReflection α α = -α := by
-- proof
  simp only [linearReflection]
  have h : 2 * ⟪α, α⟫_ℝ / ⟪α, α⟫_ℝ = 2 := by
    rw [mul_div_cancel_of_imp]
    intro h; exact absurd (inner_self_eq_zero.mp h) h₀
  rw [h, two_smul]; abel

@[path]
private lemma neg_mem_roots_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {Φ : RootSystem E}
  {α : E}
-- given
  (h : α ∈ Φ.roots) :
-- imply
  -α ∈ Φ.roots := by
-- proof
  rw [← linearReflection_self_path (Φ.roots_ne_zero α h)]
  exact Φ.reflection_closed α h α h

@[path]
private lemma foldr_comp_append_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {l₁ l₂ : List (α → α)} :
-- imply
  l₁.foldr (· ∘ ·) _root_.id ∘ l₂.foldr (· ∘ ·) _root_.id = (l₁ ++ l₂).foldr (· ∘ ·) _root_.id := by
-- proof
  induction l₁ with
  | nil => simp
  | cons f l₁ ih =>
    simp only [List.foldr_cons, List.cons_append]
    rw [← ih]; ext; simp [Function.comp]

@[path]
private lemma ofFn_linearReflection_append_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {n₁ n₂ : ℕ}
  {a₁ : Fin n₁ → E}
  {a₂ : Fin n₂ → E} :
-- imply
  List.ofFn (linearReflection ∘ Fin.append a₁ a₂) = List.ofFn (linearReflection ∘ a₁) ++ List.ofFn (linearReflection ∘ a₂) := by
-- proof
  let f₁ := linearReflection ∘ a₁
  let f₂ := linearReflection ∘ a₂
  have h (i : Fin (n₁ + n₂)) :
    (linearReflection ∘ Fin.append a₁ a₂) i = (f₁ ++ f₂) i := by
    simp only [Function.comp_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    ·
      simp only [Fin.append_left]
      change (linearReflection ∘ a₁) j = Fin.append f₁ f₂ (Fin.castAdd n₂ j)
      rw [Fin.append_left]
    ·
      simp only [Fin.append_right]
      change (linearReflection ∘ a₂) j = Fin.append f₁ f₂ (Fin.natAdd n₁ j)
      rw [Fin.append_right]
  have hfun : linearReflection ∘ Fin.append a₁ a₂ = f₁ ++ f₂ := funext h
  rw [hfun]
  exact List.ofFn_fin_append f₁ f₂

@[path]
private lemma list_foldr_weylGroupMem_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {Φ : RootSystem E}
  {l : List E}
-- given
  (h : ∀ a ∈ l, a ∈ Φ.roots) :
-- imply
  Φ.WeylGroupMem (l.foldr (fun a g => linearReflection a ∘ g) _root_.id) :=
-- proof
  l.recOn
    (motive := fun l => (∀ a ∈ l, a ∈ Φ.roots) →
      Φ.WeylGroupMem (l.foldr (fun a g => linearReflection a ∘ g) _root_.id))
    (fun _ => RootSystem.WeylGroupMem.id)
    (fun a _ ih h =>
      RootSystem.WeylGroupMem.comp (linearReflection a) _
        (RootSystem.WeylGroupMem.gen a (h a List.mem_cons_self))
        (ih (fun b hb => h b (List.mem_cons_of_mem a hb))))
    h


public abbrev RootSystem.weylGroupMem_maps_roots
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {Φ : RootSystem E}
  {g : E → E}
-- given
  (hg : Φ.WeylGroupMem g) :
-- imply
  ∀ β ∈ Φ.roots, g β ∈ Φ.roots :=
-- proof
  main hg


public abbrev foldr_refl_comp_eq
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {αs₁ αs₂ : List E}
  {x : E} :
-- imply
  (αs₁.foldr (fun a f => linearReflection a ∘ f) _root_.id) ((αs₂.foldr (fun a f => linearReflection a ∘ f) _root_.id) x) = ((αs₁ ++ αs₂).foldr (fun a f => linearReflection a ∘ f) _root_.id) x :=
-- proof
  foldr_refl_comp_eq_path (l₁ := αs₁) (l₂ := αs₂) (x := x)


public abbrev RootSystem.weylGroupMem_is_composition
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {Φ : RootSystem E}
  {g : E → E}
-- given
  (hg : Φ.WeylGroupMem g) :
-- imply
  ∃ αs : List E, (∀ a ∈ αs, a ∈ Φ.roots) ∧ g = αs.foldr (fun a f => linearReflection a ∘ f) _root_.id :=
-- proof
  weylGroupMem_is_composition_path hg


public abbrev foldr_refl_is_linear
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {αs : List E} :
-- imply
  ∃ L : E →ₗ[ℝ] E, ∀ v, L v = (αs.foldr (fun a f => linearReflection a ∘ f) _root_.id) v :=
-- proof
  foldr_refl_is_linear_path (l := αs)


public abbrev foldr_refl_eq_of_agree_on_roots
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {αs₁ αs₂ : List E}
  {S : Set E}
-- given
  (hS : Submodule.span ℝ S = ⊤)
  (h : ∀ x ∈ S, (αs₁.foldr (fun a f => linearReflection a ∘ f) _root_.id) x = (αs₂.foldr (fun a f => linearReflection a ∘ f) _root_.id) x) :
-- imply
  (αs₁.foldr (fun a f => linearReflection a ∘ f) _root_.id) = (αs₂.foldr (fun a f => linearReflection a ∘ f) _root_.id) :=
-- proof
  foldr_refl_eq_of_agree_on_roots_path (l₁ := αs₁) (l₂ := αs₂) (h_s := hS) (h := h)


public abbrev restrictToRoots_val
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {Φ : RootSystem E}
  {g : E → E}
  {β : ↥Φ.roots}
-- given
  (hg : Φ.WeylGroupMem g) :
-- imply
  (restrictToRoots Φ g β).val = g β.val :=
-- proof
  restrictToRoots_val_path hg


public abbrev linearReflection_self
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {α : E}
-- given
  (hα : α ≠ 0) :
-- imply
  linearReflection α α = -α :=
-- proof
  linearReflection_self_path hα


public abbrev RootSystem.neg_mem_roots
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {Φ : RootSystem E}
  {α : E}
-- given
  (hα : α ∈ Φ.roots) :
-- imply
  -α ∈ Φ.roots :=
-- proof
  neg_mem_roots_path hα


public abbrev foldr_comp_append
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {l₁ l₂ : List (α → α)} :
-- imply
  l₁.foldr (· ∘ ·) _root_.id ∘ l₂.foldr (· ∘ ·) _root_.id = (l₁ ++ l₂).foldr (· ∘ ·) _root_.id :=
-- proof
  foldr_comp_append_path (E := E) (l₁ := l₁) (l₂ := l₂)


public abbrev ofFn_linearReflection_append
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {n₁ n₂ : ℕ}
  {αs₁ : Fin n₁ → E}
  {αs₂ : Fin n₂ → E} :
-- imply
  (List.ofFn fun i => linearReflection (Fin.append αs₁ αs₂ i)) = (List.ofFn fun i => linearReflection (αs₁ i)) ++ List.ofFn fun i => linearReflection (αs₂ i) :=
-- proof
  ofFn_linearReflection_append_path (a₁ := αs₁) (a₂ := αs₂)


public abbrev RootSystem.list_foldr_weylGroupMem
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {Φ : RootSystem E}
  {αs : List E}
-- given
  (hαs : ∀ a ∈ αs, a ∈ Φ.roots) :
-- imply
  Φ.WeylGroupMem (αs.foldr (fun a g => linearReflection a ∘ g) _root_.id) :=
-- proof
  list_foldr_weylGroupMem_path hαs


-- created on 2026-10-24
-- updated on 2026-12-17
