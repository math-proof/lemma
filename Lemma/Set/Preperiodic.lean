module
public import Initialize.Tactic.Attr.Basic
public import Def.Dynamics.Preperiodic.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option linter.unusedVariables false
open Function


/--
[mem_forwardOrbit](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/Preperiodic.lean)
-/
@[path]
private lemma main
  {f : α → α}
  {x y : α} :
-- imply
  y ∈ forwardOrbit f x ↔ ∃ n : ℕ, f^[n] x = y := by
-- proof
  simp [forwardOrbit]

/--
[isPreperiodicPt_iff_exists_eq_iterate](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/Preperiodic.lean)
-/
@[path]
private lemma isPreperiodicPt_iff_exists_eq_iterate
  {f : α → α}
  {x : α} :
-- imply
  IsPreperiodicPt f x ↔ ∃ m n : ℕ, m < n ∧ f^[m] x = f^[n] x := by
-- proof
  constructor
  ·
    intro hfin
    have hinj : ¬Injective (fun n : ℕ => f^[n] x) := by
      intro hinj
      exact (Set.infinite_range_of_injective hinj) hfin
    obtain ⟨a, b, heq, hab⟩ := not_injective_iff.mp hinj
    if h : a < b then
      exact ⟨a, b, h, heq⟩
    else
      exact ⟨b, a, by omega, heq.symm⟩
  ·
    rintro ⟨m, n, hlt, heq⟩
    have hp : 0 < n - m := by omega
    have hperiodic : IsPeriodicPt f (n - m) (f^[m] x) := by
      rw [IsPeriodicPt]
      change f^[n - m] (f^[m] x) = f^[m] x
      rw [← iterate_add_apply]
      simpa [Nat.sub_add_cancel (Nat.le_of_lt hlt)] using heq.symm
    have hsub : forwardOrbit f x ⊆ Set.range (fun k : Fin n => f^[k.val] x) := by
      intro y hy
      rw [main] at hy
      obtain ⟨k, rfl⟩ := hy
      if hk : k < m then
        exact ⟨⟨k, hk.trans hlt⟩, rfl⟩
      else
        have hmk : m ≤ k := Nat.le_of_not_gt hk
        let t := k - m
        let r := t % (n - m)
        have hr : r < n - m := Nat.mod_lt _ hp
        refine ⟨⟨m + r, by omega⟩, ?_⟩
        calc
          _ = f^[r] (f^[m] x) := by
            rw [← iterate_add_apply]
            exact congrArg (fun j => f^[j] x) (Nat.add_comm m r)
          _ = f^[t] (f^[m] x) := hperiodic.iterate_mod_apply t
          _ = f^[m + t] x := by
            rw [← iterate_add_apply]
            congr 1
            omega
          _ = f^[k] x := by
            congr 1
            simp [t, Nat.add_sub_of_le hmk]
    exact (Set.finite_range _).subset hsub

/--
[isPreperiodicPtOfType_iff_isPeriodicPt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/Preperiodic.lean)
-/
@[path]
private lemma isPreperiodicPtOfType_iff_isPeriodicPt
  {f : α → α}
  {x : α}
  {m n : ℕ} :
-- imply
  IsPreperiodicPtOfType f m n x ↔ n > 0 ∧ IsPeriodicPt f n (f^[m] x) := by
-- proof
  constructor
  ·
    rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    rw [IsPeriodicPt]
    change f^[n] (f^[m] x) = f^[m] x
    simpa only [← iterate_add_apply, Nat.add_comm] using h
  ·
    rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    rw [IsPeriodicPt] at h
    change f^[n] (f^[m] x) = f^[m] x at h
    simpa only [← iterate_add_apply, Nat.add_comm] using h

/--
[grandOrbitRel_iff_inter_nonempty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/Preperiodic.lean)
-/
@[path]
private lemma grandOrbitRel_iff_inter_nonempty
  {f : α → α}
  {x y : α} :
-- imply
  GrandOrbitRel f x y ↔ (forwardOrbit f x ∩ forwardOrbit f y).Nonempty := by
-- proof
  constructor
  ·
    rintro ⟨m, n, heq⟩
    exact ⟨f^[m] x, ⟨⟨m, rfl⟩, ⟨n, heq.symm⟩⟩⟩
  ·
    rintro ⟨w, ⟨⟨m, hm⟩, ⟨n, hn⟩⟩⟩
    exact ⟨m, n, hm.trans hn.symm⟩

/--
[mem_forwardOrbit_self](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/Preperiodic.lean)
-/
@[path]
private lemma mem_forwardOrbit_self_path
  {f : α → α}
  {x : α} :
-- imply
  x ∈ forwardOrbit f x :=
-- proof
  ⟨0, by simp⟩

/--
[forwardOrbit_eq_range](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/Preperiodic.lean)
-/
@[path]
private lemma forwardOrbit_eq_range_path
  {f : α → α}
  {x : α} :
-- imply
  forwardOrbit f x = Set.range (fun n : ℕ => f^[n] x) :=
-- proof
  rfl

/--
[isStrictlyPreperiodicPt_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/Preperiodic.lean)
-/
@[path]
private lemma isStrictlyPreperiodicPt_iff_path
  {f : α → α}
  {x : α} :
-- imply
  IsStrictlyPreperiodicPt f x ↔ IsPreperiodicPt f x ∧ x ∉ periodicPts f :=
-- proof
  Iff.rfl

/--
[IsPreperiodicPtOfType.isPreperiodicPt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/Preperiodic.lean)
-/
@[path]
private lemma isPreperiodicPt_of_type
  {f : α → α}
  {x : α}
  {m n : ℕ}
-- given
  (h : IsPreperiodicPtOfType f m n x) :
-- imply
  IsPreperiodicPt f x := by
-- proof
  rw [isPreperiodicPt_iff_exists_eq_iterate]
  exact ⟨m, m + n, Nat.lt_add_of_pos_right h.1, h.2.symm⟩

/--
[mem_grandOrbit](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/Preperiodic.lean)
-/
@[path]
private lemma mem_grandOrbit_path
  {f : α → α}
  {x y : α} :
-- imply
  y ∈ grandOrbit f x ↔ GrandOrbitRel f x y :=
-- proof
  Iff.rfl

/--
[grandOrbitRel_refl](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/Preperiodic.lean)
-/
@[path]
private lemma grandOrbitRel_refl_eq_path
  {f : α → α}
  {x : α} :
-- imply
  GrandOrbitRel f x x :=
-- proof
  f.grandOrbitRel_refl x

/--
[GrandOrbitRel.symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/Preperiodic.lean)
-/
@[path]
private lemma GrandOrbitRel_symm_eq_path
  {f : α → α}
  {x y : α}
-- given
  (h : GrandOrbitRel f x y) :
-- imply
  GrandOrbitRel f y x :=
-- proof
  Function.GrandOrbitRel.symm h

/--
[GrandOrbitRel.trans](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/Preperiodic.lean)
-/
@[path]
private lemma GrandOrbitRel_trans_eq_path
  {f : α → α}
  {x y z : α}
-- given
  (h₀ : GrandOrbitRel f x y)
  (h₁ : GrandOrbitRel f y z) :
-- imply
  GrandOrbitRel f x z :=
-- proof
  Function.GrandOrbitRel.trans h₀ h₁

/--
[grandOrbitRel_equivalence](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/Preperiodic.lean)
-/
@[path]
private lemma grandOrbitRel_equivalence_eq_path
  {f : α → α} :
-- imply
  Equivalence (GrandOrbitRel f) :=
-- proof
  f.grandOrbitRel_equivalence


public abbrev Function.mem_forwardOrbit
  {f : α → α}
  {x y z : α}
  {m n : ℕ} :
-- imply
  y ∈ forwardOrbit f x ↔ ∃ n : ℕ, f^[n] x = y :=
-- proof
  main (f := f) (x := x) (y := y)

public abbrev Function.isPreperiodicPt_iff_exists_eq_iterate
  {f : α → α}
  {x y z : α}
  {m n : ℕ} :
-- imply
  IsPreperiodicPt f x ↔ ∃ m n : ℕ, m < n ∧ f^[m] x = f^[n] x :=
-- proof
  _root_.isPreperiodicPt_iff_exists_eq_iterate (f := f) (x := x)

public abbrev Function.isPreperiodicPtOfType_iff_isPeriodicPt
  {f : α → α}
  {x y z : α}
  {m n : ℕ} :
-- imply
  IsPreperiodicPtOfType f m n x ↔ 0 < n ∧ IsPeriodicPt f n (f^[m] x) :=
-- proof
  _root_.isPreperiodicPtOfType_iff_isPeriodicPt (f := f) (x := x) (m := m) (n := n)

public abbrev Function.grandOrbitRel_iff_inter_nonempty
  {f : α → α}
  {x y z : α} :
-- imply
  GrandOrbitRel f x y ↔ (forwardOrbit f x ∩ forwardOrbit f y).Nonempty :=
-- proof
  _root_.grandOrbitRel_iff_inter_nonempty (f := f) (x := x) (y := y)

public abbrev mem_forwardOrbit_self
  {x y z : α}
  {f : α → α}
  {x : α} :
-- imply
  x ∈ forwardOrbit f x :=
-- proof
  mem_forwardOrbit_self_path (f := f) (x := x)

public abbrev Function.forwardOrbit_eq_range
  {x y z : α}
  {m n : ℕ}
  {f : α → α}
  {x : α} :
-- imply
  forwardOrbit f x = Set.range (fun n : ℕ => f^[n] x) :=
-- proof
  forwardOrbit_eq_range_path (f := f) (x := x)

public abbrev Function.isStrictlyPreperiodicPt_iff
  {f : α → α}
  {x y z : α} :
-- imply
  IsStrictlyPreperiodicPt f x ↔ IsPreperiodicPt f x ∧ x ∉ periodicPts f :=
-- proof
  isStrictlyPreperiodicPt_iff_path (f := f) (x := x)

public abbrev Function.IsPreperiodicPtOfType.isPreperiodicPt
  {f : α → α}
  {x y z : α}
  {m n : ℕ}
-- given
  (h : IsPreperiodicPtOfType f m n x) :
-- imply
  IsPreperiodicPt f x :=
-- proof
  isPreperiodicPt_of_type (f := f) (x := x) (m := m) (n := n) h

public abbrev Function.mem_grandOrbit
  {f : α → α}
  {x y z : α} :
-- imply
  y ∈ grandOrbit f x ↔ GrandOrbitRel f x y :=
-- proof
  mem_grandOrbit_path (f := f) (x := x) (y := y)

public abbrev grandOrbitRel_refl_eq
  {x y z : α}
  {f : α → α}
  {x : α} :
-- imply
  GrandOrbitRel f x x :=
-- proof
  grandOrbitRel_refl_eq_path (f := f) (x := x)

public abbrev GrandOrbitRel_symm_eq
  {f : α → α}
  {x y z : α}
-- given
  (h : GrandOrbitRel f x y) :
-- imply
  GrandOrbitRel f y x :=
-- proof
  GrandOrbitRel_symm_eq_path (f := f) (x := x) (y := y) h

public abbrev GrandOrbitRel_trans_eq
  {f : α → α}
  {x y z : α}
-- given
  (hxy : GrandOrbitRel f x y)
  (hyz : GrandOrbitRel f y z) :
-- imply
  GrandOrbitRel f x z :=
-- proof
  GrandOrbitRel_trans_eq_path (f := f) (x := x) (y := y) (z := z) hxy hyz

public abbrev grandOrbitRel_equivalence_eq
  {f : α → α} :
-- imply
  Equivalence (GrandOrbitRel f) :=
-- proof
  grandOrbitRel_equivalence_eq_path (f := f)


-- created on 2026-10-20
-- updated on 2026-12-17
