module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Def.v1.Atlas.GeometryOfManifolds.code.DifferentialForms.Part2
open DifferentialFormSpace


public abbrev DifferentialFormSpace.d_zero_val
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {p : ℕ} :
-- imply
  inst.d (0 : Ω p) = (0 : Ω (p + 1)) := by
-- proof
  have h := inst.d_smul (0 : ℝ) (0 : Ω p)
  simp [zero_smul] at h; exact h

/--
[d_zero_val](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/DifferentialForms.lean)
-/
@[path]
private lemma main
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {p : ℕ} :
-- imply
  inst.d (0 : Ω p) = (0 : Ω (p + 1)) :=
-- proof
  DifferentialFormSpace.d_zero_val

public abbrev DifferentialFormSpace.exact_is_closed
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {p : ℕ}
  {α : Ω (p + 1)}
-- given
  (h : IsExact' VF α) :
-- imply
  IsClosed' VF α := by
-- proof
  obtain ⟨β, hβ⟩ := h
  unfold IsClosed'
  rw [hβ, inst.d_squared]

/--
[exact_is_closed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/DifferentialForms.lean)
-/
@[path]
private lemma exact_is_closed_path
  {Ω : ℕ → Type*} [DifferentialFormSpace Ω VF]
  {p : ℕ}
  {α : Ω (p + 1)}
-- given
  (h : IsExact' VF α) :
-- imply
  IsClosed' VF α :=
-- proof
  DifferentialFormSpace.exact_is_closed h

public abbrev DFSMorphism.pullback_closed
  {Ω₁ Ω₂ : ℕ → Type*} [inst₁ : DifferentialFormSpace Ω₁ VF₁] [inst₂ : DifferentialFormSpace Ω₂ VF₂]
  {φ : DFSMorphism Ω₁ VF₁ Ω₂ VF₂}
  {p : ℕ}
  {α : Ω₂ p}
-- given
  (h : DifferentialFormSpace.IsClosed' VF₂ α) :
-- imply
  DifferentialFormSpace.IsClosed' VF₁ (φ.pullback α) := by
-- proof
  unfold DifferentialFormSpace.IsClosed' at *
  rw [← φ.pullback_comm_d, h]
  have : φ.pullback (0 : Ω₂ (p + 1)) = 0 := by
    have := φ.pullback_smul (0 : ℝ) (0 : Ω₂ (p + 1))
    simp [zero_smul] at this; exact this
  exact this

/--
[DFSMorphism.pullback_closed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/DifferentialForms.lean)
-/
@[path]
private lemma pullback_closed_path
  {Ω₁ Ω₂ : ℕ → Type*} [DifferentialFormSpace Ω₁ VF₁] [DifferentialFormSpace Ω₂ VF₂]
  {φ : DFSMorphism Ω₁ VF₁ Ω₂ VF₂}
  {p : ℕ}
  {α : Ω₂ p}
-- given
  (h : DifferentialFormSpace.IsClosed' VF₂ α) :
-- imply
  DifferentialFormSpace.IsClosed' VF₁ (φ.pullback α) :=
-- proof
  DFSMorphism.pullback_closed h

public abbrev DFSMorphism.pullback_exact
  {Ω₁ Ω₂ : ℕ → Type*} [inst₁ : DifferentialFormSpace Ω₁ VF₁] [inst₂ : DifferentialFormSpace Ω₂ VF₂]
  {φ : DFSMorphism Ω₁ VF₁ Ω₂ VF₂}
  {p : ℕ}
  {α : Ω₂ (p + 1)}
-- given
  (h : DifferentialFormSpace.IsExact' VF₂ α) :
-- imply
  DifferentialFormSpace.IsExact' VF₁ (φ.pullback α) := by
-- proof
  obtain ⟨β, hβ⟩ := h
  exact ⟨φ.pullback β, by rw [hβ, φ.pullback_comm_d]⟩

/--
[DFSMorphism.pullback_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/DifferentialForms.lean)
-/
@[path]
private lemma pullback_exact_path
  {Ω₁ Ω₂ : ℕ → Type*} [DifferentialFormSpace Ω₁ VF₁] [DifferentialFormSpace Ω₂ VF₂]
  {φ : DFSMorphism Ω₁ VF₁ Ω₂ VF₂}
  {p : ℕ}
  {α : Ω₂ (p + 1)}
-- given
  (h : DifferentialFormSpace.IsExact' VF₂ α) :
-- imply
  DifferentialFormSpace.IsExact' VF₁ (φ.pullback α) :=
-- proof
  DFSMorphism.pullback_exact h

public abbrev DFSMorphism.id_pullback
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {p : ℕ}
  {α : Ω p} :
-- imply
  (@DFSMorphism.id Ω VF inst).pullback α = α :=
-- proof
  rfl

/--
[DFSMorphism.id_pullback](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/DifferentialForms.lean)
-/
@[path]
private lemma id_pullback_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {p : ℕ}
  {α : Ω p} :
-- imply
  (@DFSMorphism.id Ω VF inst).pullback α = α :=
-- proof
  DFSMorphism.id_pullback (α := α)

public abbrev fMul_zero_eq
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {p : ℕ}
  {f : Ω 0} :
-- imply
  inst.fMul f (0 : Ω p) = 0 := by
-- proof
  apply DifferentialFormSpace.fMul_zero f

/--
[fMul_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/DifferentialForms.lean)
-/
@[path]
private lemma fMul_zero_eq_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {p : ℕ}
  {f : Ω 0} :
-- imply
  inst.fMul f (0 : Ω p) = 0 :=
-- proof
  fMul_zero_eq (f := f)

public abbrev d_neg_eq
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {p : ℕ}
  {α : Ω p} :
-- imply
  inst.d (-α) = -inst.d α := by
-- proof
  apply DifferentialFormSpace.d_neg α

/--
[d_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/DifferentialForms.lean)
-/
@[path]
private lemma d_neg_eq_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {p : ℕ}
  {α : Ω p} :
-- imply
  inst.d (-α) = -inst.d α :=
-- proof
  d_neg_eq (α := α)

public abbrev cartan_step_eq
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {X : VF}
  {p : ℕ}
  {β : Ω (p + 1)}
-- given
  (h : ∀ γ : Ω p, inst.d (inst.L X γ) = inst.d (inst.ι X (inst.d γ))) :
-- imply
  inst.L X β = inst.d (inst.ι X β) + inst.ι X (inst.d β) := by
-- proof
  apply DifferentialFormSpace.cartan_step X h β

/--
[cartan_step](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/DifferentialForms.lean)
-/
@[path]
private lemma cartan_step_eq_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {X : VF}
  {p : ℕ}
  {β : Ω (p + 1)}
-- given
  (h : ∀ γ : Ω p, inst.d (inst.L X γ) = inst.d (inst.ι X (inst.d γ))) :
-- imply
  inst.L X β = inst.d (inst.ι X β) + inst.ι X (inst.d β) :=
-- proof
  cartan_step_eq (X := X) (β := β) h

public abbrev cartan_formula_eq
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {X : VF}
  {p : ℕ}
  {α : Ω (p + 1)} :
-- imply
  inst.L X α = inst.d (inst.ι X α) + inst.ι X (inst.d α) := by
-- proof
  apply DifferentialFormSpace.cartan_formula X α

/--
[cartan_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/DifferentialForms.lean)
-/
@[path]
private lemma cartan_formula_eq_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {X : VF}
  {p : ℕ}
  {α : Ω (p + 1)} :
-- imply
  inst.L X α = inst.d (inst.ι X α) + inst.ι X (inst.d α) :=
-- proof
  cartan_formula_eq (X := X) (α := α)


-- created on 2026-10-23
-- updated on 2026-12-14
