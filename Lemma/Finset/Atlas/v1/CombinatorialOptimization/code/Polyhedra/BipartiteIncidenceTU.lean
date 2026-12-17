module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Syntax.LinearAlgebra.Matrix.Pow
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Matrix SimpleGraph Finset


/--
[neg_one_pow_mul_mem_signType_range](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/Polyhedra/BipartiteIncidenceTU.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {d : ℤ}
-- given
  (_ : d ∈ Set.range (SignType.cast : SignType → ℤ)) :
-- imply
  (-1 : ℤ) ^ n * d ∈ Set.range (SignType.cast : SignType → ℤ) := by
-- proof
  obtain ⟨s, rfl⟩ := ‹d ∈ Set.range (SignType.cast : SignType → ℤ)›
  obtain h | h := neg_one_pow_eq_or ℤ n
  ·
    rw [h]
    fin_cases s
    · exact ⟨SignType.zero, rfl⟩
    · exact ⟨SignType.neg, rfl⟩
    · exact ⟨SignType.pos, rfl⟩
  ·
    rw [h]
    fin_cases s
    · exact ⟨SignType.zero, rfl⟩
    · exact ⟨SignType.pos, by simp⟩
    · exact ⟨SignType.neg, by simp⟩

/--
[Matrix.det_eq_zero_of_row_combination](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/Polyhedra/BipartiteIncidenceTU.lean)
-/
@[path]
private lemma det_eq_zero_of_row_combination_aux
  {k : ℕ}
  {M : ℤ ^ [k, k]}
  {c : Fin k → ℤ}
-- given
  (h : c ≠ 0)
  (h₀ : ∀ j, ∑ i, (c : Fin k → ℤ)[i] * M i j = 0) :
-- imply
  M.det = 0 := by
-- proof
  apply Matrix.det_eq_zero_of_not_linearIndependent_rows
  rw [linearIndependent_iff']
  push Not
  refine ⟨Finset.univ, c, ?_, ?_⟩
  ·
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact h₀ j
  ·
    simp only [Function.ne_iff] at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_univ i, hi⟩

/--
[Sym2.eq_mk_of_mem_of_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/Polyhedra/BipartiteIncidenceTU.lean)
-/
@[path]
private lemma sym2_eq_mk_of_mem_of_mem_aux
  {a b : V}
  {e : Sym2 V}
-- given
  (h₀ : a ∈ e)
  (h₁ : b ∈ e)
  (h : a ≠ b) :
-- imply
  e = s(a, b) := by
-- proof
  induction e using Sym2.ind with
  | h x y =>
    have ha := Sym2.mem_iff.mp h₀
    have hb := Sym2.mem_iff.mp h₁
    obtain hax | hay := ha <;> obtain hbx | hby := hb
    · exact absurd (hax.trans hbx.symm) h
    · rw [← hax, ← hby]
    · rw [Sym2.eq_swap, ← hay, ← hbx]
    · exact absurd (hay.trans hby.symm) h

/--
[SimpleGraph.incMatrix_isTotallyUnimodular_of_isBipartite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/Polyhedra/BipartiteIncidenceTU.lean)
-/
@[path]
private lemma inc_matrix_is_totally_unimodular_of_is_bipartite_aux
  [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
-- given
  (_ : G.IsBipartite) :
-- imply
  (incMatrix ℤ G).IsTotallyUnimodular := by
-- proof
  obtain ⟨c⟩ := ‹G.IsBipartite›
  refine Nat.rec ?_ ?_
  ·
    intro f g hf hg
    simp [det_isEmpty]
    exact ⟨1, rfl⟩
  ·
    intro n ih f g hf hg
    set M := (incMatrix ℤ G).submatrix f g with hM_def
    have hM01 : ∀ i j, M i j = 0 ∨ M i j = 1 := by
      intro i j; simp only [M, submatrix_apply]
      obtain h | h := em (g j ∈ G.incidenceSet (f i))
      ·
        right
        rwa [incMatrix_apply_eq_one_iff]
      ·
        left
        rwa [incMatrix_apply_eq_zero_iff]
    if hcol_zero : ∃ j : Fin (n + 1), ∀ i, M i j = 0 then
      obtain ⟨j, hj⟩ := hcol_zero
      rw [show M.det = 0 from det_eq_zero_of_column_eq_zero j hj]
      exact ⟨0, by simp⟩
    else
      push Not at hcol_zero
      if hcol_one : ∃ j : Fin (n + 1), ∃! i, M i j ≠ 0 then
        obtain ⟨j, i, hi_ne, hi_uniq⟩ := hcol_one
        have hi1 : M i j = 1 := (hM01 i j).resolve_left hi_ne
        have hdet : M.det = (-1) ^ ((↑i : ℕ) + (↑j : ℕ)) * (M.submatrix i.succAbove j.succAbove).det := by
          rw [det_succ_column M j]
          conv_rhs => rw [show (-1 : ℤ) ^ ((↑i : ℕ) + (↑j : ℕ)) * (M.submatrix i.succAbove j.succAbove).det =
            (-1) ^ ((↑i : ℕ) + (↑j : ℕ)) * M i j * (M.submatrix i.succAbove j.succAbove).det by
              rw [hi1]
              ring]
          apply Finset.sum_eq_single i
          ·
            intro b _ hbi
            simp [show M b j = 0 by by_contra hb; exact hbi (hi_uniq b hb)]
          ·
            intro hi_mem
            exact absurd (Finset.mem_univ i) hi_mem
        have hminor : M.submatrix i.succAbove j.succAbove =
          (incMatrix ℤ G).submatrix (f ∘ i.succAbove) (g ∘ j.succAbove) := by
          ext a b; simp [M, submatrix_apply]
        rw [hdet, hminor]
        apply main
        exact ih (f ∘ i.succAbove) (g ∘ j.succAbove)
          (hf.comp Fin.succAbove_right_injective)
          (hg.comp Fin.succAbove_right_injective)
      else
        push Not at hcol_one
        set w : Fin (n + 1) → ℤ := fun i => if (c (f i) : Fin 2) = 0 then 1 else -1
        have hw_ne : w ≠ 0 := by
          intro heq; have h0 : w 0 = 0 := congr_fun heq 0
          simp only [w] at h0; split_ifs at h0; omega
        suffices hsum : ∀ j, ∑ i, w i * M i j = 0 by
          rw [det_eq_zero_of_row_combination_aux hw_ne hsum]
          exact ⟨0, by simp⟩
        intro j
        obtain ⟨i₁, hi₁_ne⟩ := hcol_zero j
        have hi₁_eq : M i₁ j = 1 := (hM01 i₁ j).resolve_left hi₁_ne
        have ⟨i₂, hi₂_ne, hi₂_neq⟩ : ∃ i₂, M i₂ j ≠ 0 ∧ i₂ ≠ i₁ := by
          by_contra hall; push Not at hall
          exact hcol_one j ⟨i₁, hi₁_ne, fun y hy => hall y hy⟩
        have hi₂_eq : M i₂ j = 1 := (hM01 i₂ j).resolve_left hi₂_ne
        have hfi₁_info : f i₁ ∈ (g j : Sym2 V) ∧ g j ∈ G.edgeSet := by
          have h := hi₁_eq
          simp only [M, submatrix_apply, incMatrix_apply_eq_one_iff] at h
          exact ⟨h.2, h.1⟩
        have hfi₂_mem : f i₂ ∈ (g j : Sym2 V) := by
          have h := hi₂_eq
          simp only [M, submatrix_apply, incMatrix_apply_eq_one_iff] at h
          exact h.2
        have hfi_ne : f i₁ ≠ f i₂ := fun heq => hi₂_neq.symm (hf heq)
        have hgj_eq : g j = s(f i₁, f i₂) :=
          sym2_eq_mk_of_mem_of_mem_aux hfi₁_info.1 hfi₂_mem hfi_ne
        have hadj : G.Adj (f i₁) (f i₂) := by
          simpa [hgj_eq] using hfi₁_info.2
        have hcolor_ne : c (f i₁) ≠ c (f i₂) := c.valid hadj
        have h_only_two : ∀ i, M i j ≠ 0 → i = i₁ ∨ i = i₂ := by
          intro i hi
          have hi_eq : M i j = 1 := (hM01 i j).resolve_left hi
          have hfi_mem : f i ∈ (g j : Sym2 V) := by
            have h := hi_eq
            simp only [M, submatrix_apply, incMatrix_apply_eq_one_iff] at h
            exact h.2
          rw [hgj_eq] at hfi_mem
          obtain heq | heq := Sym2.mem_iff.mp hfi_mem
          ·
            left
            exact hf heq
          ·
            right
            exact hf heq
        have h_split : ∀ i, w i * M i j = if i = i₁ ∨ i = i₂ then w i else 0 := by
          intro i
          obtain h | h := hM01 i j
          ·
            simp only [h, mul_zero]
            split_ifs with hif
            · obtain rfl | rfl := hif <;> simp_all
            · rfl
          ·
            have hi := h_only_two i (by simp [h])
            simp [h, hi]
        simp_rw [h_split]
        rw [Finset.sum_ite]
        simp only [Finset.sum_const_zero, add_zero]
        have hfilter : Finset.univ.filter (fun i => i = i₁ ∨ i = i₂) = {i₁, i₂} := by
          ext i; simp
        rw [hfilter, Finset.sum_pair hi₂_neq.symm]
        simp only [w]
        omega

/--
[SimpleGraph.constraintMatrix_isTotallyUnimodular_of_isBipartite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/Polyhedra/BipartiteIncidenceTU.lean)
-/
@[path]
private lemma constraint_matrix_is_totally_unimodular_of_is_bipartite_aux
  [DecidableEq V]
  [Fintype V]
  [DecidableEq (Sym2 V)]
  {G : SimpleGraph V} [DecidableRel G.Adj]
-- given
  (_ : G.IsBipartite) :
-- imply
  ((incMatrix ℤ G).fromRows (-1 : Matrix (Sym2 V) (Sym2 V) ℤ)).IsTotallyUnimodular := by
-- proof
  apply Matrix.IsTotallyUnimodular.fromRows_unitlike
  · exact inc_matrix_is_totally_unimodular_of_is_bipartite_aux ‹G.IsBipartite›
  ·
    intro _ i
    refine ⟨i, SignType.neg, ?_⟩
    ext j
    simp only [Matrix.neg_apply, Matrix.one_apply, Pi.single_apply, SignType.cast]
    split_ifs <;> simp_all


public abbrev neg_one_pow_mul_mem_signType_range
  {n : ℕ}
  {d : ℤ}
  (hd : d ∈ Set.range (SignType.cast : SignType → ℤ)) :
  (-1 : ℤ) ^ n * d ∈ Set.range (SignType.cast : SignType → ℤ) :=
  main hd

public abbrev Matrix.det_eq_zero_of_row_combination
  {k : ℕ}
  {M : Matrix (Fin k) (Fin k) ℤ}
  {c : Fin k → ℤ}
  (hc : c ≠ 0)
  (hsum : ∀ j, ∑ i, c i * M i j = 0) :
  M.det = 0 :=
  det_eq_zero_of_row_combination_aux hc hsum

public abbrev Sym2.eq_mk_of_mem_of_mem
  {a b : V}
  {e : Sym2 V}
  (ha : a ∈ e)
  (hb : b ∈ e)
  (hab : a ≠ b) :
  e = s(a, b) :=
  sym2_eq_mk_of_mem_of_mem_aux ha hb hab

public abbrev SimpleGraph.incMatrix_isTotallyUnimodular_of_isBipartite
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  (hG : G.IsBipartite) :
  (incMatrix ℤ G).IsTotallyUnimodular :=
  inc_matrix_is_totally_unimodular_of_is_bipartite_aux hG

public abbrev SimpleGraph.constraintMatrix_isTotallyUnimodular_of_isBipartite
  [DecidableEq V]
  [Fintype V]
  [DecidableEq (Sym2 V)]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  (hG : G.IsBipartite) :
  ((incMatrix ℤ G).fromRows (-1 : Matrix (Sym2 V) (Sym2 V) ℤ)).IsTotallyUnimodular :=
  constraint_matrix_is_totally_unimodular_of_is_bipartite_aux hG


-- created on 2026-10-23
-- updated on 2026-12-17
