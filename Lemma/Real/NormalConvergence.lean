module
public import Initialize.Tactic.Attr.Basic
public import Def.Topology.Algebra.InfiniteSum.NormalConvergence.Part2
open Topology
open scoped ENNReal


public abbrev eq_zero_of_supNormOn_empty
  {E X : Type*} [SeminormedAddCommGroup E]
-- given
  (g : X → E) :
-- imply
  supNormOn g ∅ = 0 := by
-- proof
  unfold supNormOn
  rw [iSup_of_empty]
  rfl

/--
[NormalConvergence](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Normed/Series/NormalConvergence.lean)
-/
@[path]
private lemma main
  [SeminormedAddCommGroup E]
-- given
  (g : X → E) :
-- imply
  supNormOn g ∅ = 0 :=
-- proof
  eq_zero_of_supNormOn_empty g


public abbrev eq_zero_of_supNormOn_zero
  {E X : Type*} [SeminormedAddCommGroup E]
-- given
  (S : Set X) :
-- imply
  supNormOn (0 : X → E) S = 0 := by
-- proof
  simp [supNormOn]

/--
[NormalConvergence](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Normed/Series/NormalConvergence.lean)
-/
@[path]
private lemma eq_zero_of_supNormOn_zero_path
  [SeminormedAddCommGroup E]
-- given
  (S : Set X) :
-- imply
  supNormOn (0 : X → E) S = 0 :=
-- proof
  eq_zero_of_supNormOn_zero S


public abbrev le_supNormOn_of_subset
  {E X : Type*} [SeminormedAddCommGroup E]
  {S T : Set X}
-- given
  (h : T ⊆ S)
  (g : X → E) :
-- imply
  supNormOn g T ≤ supNormOn g S := by
-- proof
  unfold supNormOn
  apply iSup_mono'
  intro x
  exact ⟨⟨x.1, h x.2⟩, le_rfl⟩

/--
[NormalConvergence](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Normed/Series/NormalConvergence.lean)
-/
@[path]
private lemma le_supNormOn_of_subset_path
  [SeminormedAddCommGroup E]
  {S T : Set X}
-- given
  (h : T ⊆ S)
  (g : X → E) :
-- imply
  supNormOn g T ≤ supNormOn g S :=
-- proof
  le_supNormOn_of_subset h g


public abbrev convergesNormallyOn_of_empty
  {E X : Type*} [SeminormedAddCommGroup E]
-- given
  (f : ℕ → X → E) :
-- imply
  ConvergesNormallyOn f ∅ := by
-- proof
  simp [ConvergesNormallyOn]

/--
[NormalConvergence](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Normed/Series/NormalConvergence.lean)
-/
@[path]
private lemma convergesNormallyOn_of_empty_path
  [SeminormedAddCommGroup E]
-- given
  (f : ℕ → X → E) :
-- imply
  ConvergesNormallyOn f ∅ :=
-- proof
  convergesNormallyOn_of_empty f


public abbrev convergesNormallyOn_of_zero
  {E X : Type*} [SeminormedAddCommGroup E]
-- given
  (S : Set X) :
-- imply
  ConvergesNormallyOn (0 : ℕ → X → E) S := by
-- proof
  simp [ConvergesNormallyOn]

/--
[NormalConvergence](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Normed/Series/NormalConvergence.lean)
-/
@[path]
private lemma convergesNormallyOn_of_zero_path
  [SeminormedAddCommGroup E]
-- given
  (S : Set X) :
-- imply
  ConvergesNormallyOn (0 : ℕ → X → E) S :=
-- proof
  convergesNormallyOn_of_zero S


public abbrev convergesLocallyNormallyOn_of_empty
  {E X : Type*} [SeminormedAddCommGroup E] [TopologicalSpace X]
-- given
  (f : ℕ → X → E) :
-- imply
  ConvergesLocallyNormallyOn f ∅ :=
-- proof
  fun x h_x => absurd h_x (Set.notMem_empty x)

/--
[NormalConvergence](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Normed/Series/NormalConvergence.lean)
-/
@[path]
private lemma convergesLocallyNormallyOn_of_empty_path
  [SeminormedAddCommGroup E] [TopologicalSpace X]
-- given
  (f : ℕ → X → E) :
-- imply
  ConvergesLocallyNormallyOn f ∅ :=
-- proof
  convergesLocallyNormallyOn_of_empty f


public abbrev convergesLocallyNormallyOn_of_zero
  {E X : Type*} [SeminormedAddCommGroup E] [TopologicalSpace X]
-- given
  (S : Set X) :
-- imply
  ConvergesLocallyNormallyOn (0 : ℕ → X → E) S := by
-- proof
  intro x _
  exact ⟨Set.univ, Filter.univ_mem, by simp⟩

/--
[NormalConvergence](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Normed/Series/NormalConvergence.lean)
-/
@[path]
private lemma convergesLocallyNormallyOn_of_zero_path
  [SeminormedAddCommGroup E] [TopologicalSpace X]
-- given
  (S : Set X) :
-- imply
  ConvergesLocallyNormallyOn (0 : ℕ → X → E) S :=
-- proof
  convergesLocallyNormallyOn_of_zero S


public abbrev ConvergesNormallyOn.of_subset
  {E X : Type*} [SeminormedAddCommGroup E]
  {f : ℕ → X → E} {S T : Set X}
-- given
  (h : ConvergesNormallyOn f S)
  (h_T : T ⊆ S) :
-- imply
  ConvergesNormallyOn f T := by
-- proof
  unfold ConvergesNormallyOn at h ⊢
  exact ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun n => le_supNormOn_of_subset h_T _)

/--
[NormalConvergence](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Normed/Series/NormalConvergence.lean)
-/
@[path]
private lemma convergesNormallyOn_of_subset_path
  [SeminormedAddCommGroup E]
  {f : ℕ → X → E} {S T : Set X}
-- given
  (h : ConvergesNormallyOn f S)
  (h_T : T ⊆ S) :
-- imply
  ConvergesNormallyOn f T :=
-- proof
  h.of_subset h_T


public abbrev ConvergesLocallyNormallyOn.exists_nhds_inter'
  {E X : Type*} [SeminormedAddCommGroup E] [TopologicalSpace X]
  {f : ℕ → X → E} {S : Set X} {x : X}
-- given
  (h : ConvergesLocallyNormallyOn f S)
  (h_x : x ∈ S) :
-- imply
  ∃ U ∈ nhds x, ConvergesNormallyOn f (U ∩ S) :=
-- proof
  h x h_x

/--
[NormalConvergence](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Normed/Series/NormalConvergence.lean)
-/
@[path]
private lemma exists_nhds_inter'_path
  [SeminormedAddCommGroup E] [TopologicalSpace X]
  {f : ℕ → X → E} {S : Set X} {x : X}
-- given
  (h : ConvergesLocallyNormallyOn f S)
  (h_x : x ∈ S) :
-- imply
  ∃ U ∈ nhds x, ConvergesNormallyOn f (U ∩ S) :=
-- proof
  h.exists_nhds_inter' h_x


public abbrev ConvergesLocallyNormallyOn.of_subset
  {E X : Type*} [SeminormedAddCommGroup E] [TopologicalSpace X]
  {f : ℕ → X → E} {S T : Set X}
-- given
  (h : ConvergesLocallyNormallyOn f S)
  (h_T : T ⊆ S) :
-- imply
  ConvergesLocallyNormallyOn f T := by
-- proof
  intro x h_x
  obtain ⟨U, hU, hconv⟩ := h x (h_T h_x)
  exact ⟨U, hU, ConvergesNormallyOn.of_subset hconv (Set.inter_subset_inter (fun _ h_x => h_x) h_T)⟩

/--
[NormalConvergence](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Normed/Series/NormalConvergence.lean)
-/
@[path]
private lemma convergesLocallyNormallyOn_of_subset_path
  [SeminormedAddCommGroup E] [TopologicalSpace X]
  {f : ℕ → X → E} {S T : Set X}
-- given
  (h : ConvergesLocallyNormallyOn f S)
  (h_T : T ⊆ S) :
-- imply
  ConvergesLocallyNormallyOn f T :=
-- proof
  h.of_subset h_T


-- created on 2026-10-10
-- updated on 2026-12-14
