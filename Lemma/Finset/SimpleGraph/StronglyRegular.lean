module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Notation.Algebra.Power
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option linter.unusedVariables false
open scoped BigOperators


/--
[adj_of_adj_of_adj_of_mu_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
@[path]
private lemma main
  [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ : ℕ}
  {u v w : V}
-- given
  (h : G.IsSRGWith n k ℓ 0)
  (h_uv : G.Adj u v)
  (h_vw : G.Adj v w)
  (h_uw : u ≠ w) :
-- imply
  G.Adj u w := by
-- proof
  by_contra huw'
  exact (Fintype.card_eq_zero_iff.mp (h.of_not_adj h_uw huw')).false
    ⟨v, G.mem_commonNeighbors.2 ⟨h_uv, h_vw.symm⟩⟩

/--
[srg_walk_eq_or_adj_mu_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
@[path]
private lemma srg_walk_eq_or_adj_mu_zero_path
  [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ : ℕ}
  {v w : V}
-- given
  (h : G.IsSRGWith n k ℓ 0)
  (p : G.Walk v w) :
-- imply
  v = w ∨ G.Adj v w := by
-- proof
  induction p with
  | nil => exact Or.inl rfl
  | @cons u v w huv _ ih =>
    obtain rfl | hvw := ih
    · exact Or.inr huv
    ·
      if h_uw : u = w then
        exact Or.inl h_uw
      else
        exact Or.inr (main h huv hvw h_uw)

/--
[srg_eq_top_of_connected_mu_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
@[path]
private lemma srg_eq_top_of_connected_mu_zero_path
  [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ : ℕ}
-- given
  (h : G.IsSRGWith n k ℓ 0)
  (h_conn : G.Connected) :
-- imply
  G = ⊤ := by
-- proof
  ext v w
  constructor
  · exact fun hvw => hvw.ne
  ·
    intro hvw
    obtain rfl | hvw' :=
      (h_conn.preconnected v w).elim (srg_walk_eq_or_adj_mu_zero_path h)
    · exact (hvw rfl).elim
    · exact hvw'

/--
[srg_sum_eq_zero_of_eigenvector](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
@[path]
private lemma srg_sum_eq_zero_of_eigenvector_path
  [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {k : ℕ}
  {x : ℂ}
  {v : V → ℂ}
-- given
  (h_reg : G.IsRegularOfDegree k)
  (h_x : x ≠ (k : ℂ))
  (h_v : (G.adjMatrix ℂ).mulVec v = x • v) :
-- imply
  (∑ i, v i) = 0 := by
-- proof
  classical
  have hleft : Matrix.vecMul (fun _ : V => (1 : ℂ)) (G.adjMatrix ℂ) =
    fun _ => (k : ℂ) := by
    funext i
    simp [h_reg i]
  have hdot := Matrix.dotProduct_mulVec (fun _ : V => (1 : ℂ)) (G.adjMatrix ℂ) v
  rw [h_v, hleft] at hdot
  have hsum : x * (∑ i, v i) = (k : ℂ) * ∑ i, v i := by
    simpa [dotProduct, Finset.mul_sum] using hdot
  have hprod : (x - (k : ℂ)) * (∑ i, v i) = 0 := by
    rw [sub_mul]
    exact sub_eq_zero.mpr hsum
  obtain h | h := mul_eq_zero.mp hprod
  · exact (sub_ne_zero.mpr h_x h).elim
  · exact h

/--
[srg_of_one_mulVec_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
@[path]
private lemma srg_of_one_mulVec_eq_zero_path
  [Fintype V]
  {v : V → ℂ}
-- given
  (h_v : (∑ i, v i) = 0) :
-- imply
  (Matrix.of (1 : V → V → ℂ)).mulVec v = 0 := by
-- proof
  funext i
  simp [Matrix.mulVec, dotProduct, h_v]

/--
[srg_compl_mulVec_eq_neg_add](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
@[path]
private lemma srg_compl_mulVec_eq_neg_add_path
  [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {x : ℂ}
  {v : V → ℂ}
-- given
  (h_vsum : (∑ i, v i) = 0)
  (h_v : (G.adjMatrix ℂ).mulVec v = x • v) :
-- imply
  (Gᶜ.adjMatrix ℂ).mulVec v = -(v + x • v) := by
-- proof
  have hmat := G.one_add_adjMatrix_add_compl_adjMatrix_eq_of_one ℂ
  rw [G.compl_adjMatrix_eq_adjMatrix_compl ℂ] at hmat
  have happ := congrArg (fun M : Matrix V V ℂ => M.mulVec v) hmat
  simp only [Matrix.add_mulVec, Matrix.one_mulVec] at happ
  rw [h_v, srg_of_one_mulVec_eq_zero_path h_vsum] at happ
  simpa only [zero_add] using eq_neg_of_add_eq_zero_right happ

/--
[srg_eigenvector_quadratic](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
@[path]
private lemma srg_eigenvector_quadratic_path
  [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}
  {x : ℂ}
  {v : V → ℂ}
-- given
  (h : G.IsSRGWith n k ℓ μ)
  (h_x : x ≠ (k : ℂ))
  (h_v0 : v ≠ 0)
  (h_v : (G.adjMatrix ℂ).mulVec v = x • v) :
-- imply
  x² = ((ℓ : ℂ) - (μ : ℂ)) * x + ((k : ℂ) - (μ : ℂ)) := by
-- proof
  classical
  have hvsum := srg_sum_eq_zero_of_eigenvector_path h.regular h_x h_v
  have hvcompl := srg_compl_mulVec_eq_neg_add_path hvsum h_v
  have hmat := h.matrix_eq (α := ℂ)
  have happ := congrArg (fun M : Matrix V V ℂ => M.mulVec v) hmat
  simp only [pow_two, ← Matrix.mulVec_mulVec, h_v, Matrix.mulVec_smul,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at happ
  rw [hvcompl] at happ
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    simpa only [Pi.zero_apply] using (Function.ne_iff.mp h_v0)
  have happi := congrFun happ i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, nsmul_eq_mul] at happi
  apply mul_right_cancel₀ hi
  calc
    _ = x * (x * v i) := by ring
    _ = (k : ℂ) * v i + (ℓ : ℂ) * (x * v i) + (μ : ℂ) * -(v i + x * v i) := happi
    _ = (((ℓ : ℂ) - (μ : ℂ)) * x + ((k : ℂ) - (μ : ℂ))) * v i := by ring

/--
[nonprincipal_eigenvalue_quadratic](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
@[path]
private lemma nonprincipal_eigenvalue_quadratic_path
  [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}
  {x : ℂ}
-- given
  (h : G.IsSRGWith n k ℓ μ)
  (h_x : x ≠ (k : ℂ))
  (h_eig : Module.End.HasEigenvalue (Matrix.toLin' (G.adjMatrix ℂ)) x) :
-- imply
  x² = ((ℓ : ℂ) - (μ : ℂ)) * x + ((k : ℂ) - (μ : ℂ)) := by
-- proof
  obtain ⟨v, hv⟩ := h_eig.exists_hasEigenvector
  have hvapp := hv.apply_eq_smul
  rw [Matrix.toLin'_apply] at hvapp
  exact srg_eigenvector_quadratic_path h h_x hv.2 hvapp

/--
[srg_connected_mu_zero_complete](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
@[path]
private lemma srg_connected_mu_zero_complete_path
  [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ : ℕ}
-- given
  (h : G.IsSRGWith n k ℓ 0)
  (h_conn : G.Connected) :
-- imply
  G = ⊤ :=
-- proof
  srg_eq_top_of_connected_mu_zero_path h h_conn

/--
[srg_reachable_eq_or_adj_mu_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
@[path]
private lemma srg_reachable_eq_or_adj_mu_zero_path
  [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ : ℕ}
  {v w : V}
-- given
  (h : G.IsSRGWith n k ℓ 0)
  (h_re : G.Reachable v w) :
-- imply
  v = w ∨ G.Adj v w :=
-- proof
  h_re.elim (srg_walk_eq_or_adj_mu_zero_path h)

/--
[srg_nonprincipal_eigenvalue_quadratic](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
@[path]
private lemma srg_nonprincipal_eigenvalue_quadratic_path
  [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}
  {x : ℂ}
-- given
  (h : G.IsSRGWith n k ℓ μ)
  (h_x : x ≠ (k : ℂ))
  (h_eig : Module.End.HasEigenvalue (Matrix.toLin' (G.adjMatrix ℂ)) x) :
-- imply
  x² = ((ℓ : ℂ) - (μ : ℂ)) * x + ((k : ℂ) - (μ : ℂ)) :=
-- proof
  nonprincipal_eigenvalue_quadratic_path h h_x h_eig

/--
[_root_.SimpleGraph.IsSRGWith.adj_of_adj_of_adj_of_mu_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
@[path]
private lemma SimpleGraph_IsSRGWith_adj_of_adj_of_adj_of_mu_zero_eq_path
  [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ : ℕ}
  {u v w : V}
-- given
  (h : G.IsSRGWith n k ℓ 0)
  (h_uv : G.Adj u v)
  (h_vw : G.Adj v w)
  (h_uw : u ≠ w) :
-- imply
  G.Adj u w :=
-- proof
  main h h_uv h_vw h_uw

/--
[_root_.SimpleGraph.IsSRGWith.nonprincipal_eigenvalue_quadratic](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
@[path]
private lemma SimpleGraph_IsSRGWith_nonprincipal_eigenvalue_quadratic_eq_path
  [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}
  {x : ℂ}
-- given
  (h : G.IsSRGWith n k ℓ μ)
  (h_x : x ≠ (k : ℂ))
  (h_eig : Module.End.HasEigenvalue (Matrix.toLin' (G.adjMatrix ℂ)) x) :
-- imply
  x² = ((ℓ : ℂ) - (μ : ℂ)) * x + ((k : ℂ) - (μ : ℂ)) :=
-- proof
  nonprincipal_eigenvalue_quadratic_path h h_x h_eig

/--
[adj_of_adj_of_adj_of_mu_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
public abbrev _root_.SimpleGraph.IsSRGWith.adj_of_adj_of_adj_of_mu_zero
  {V : Type*} [Fintype V] {n k ℓ : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
  (h : G.IsSRGWith n k ℓ 0) {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w)
  (huw : u ≠ w) : G.Adj u w :=
  main h huv hvw huw

/--
[srg_walk_eq_or_adj_mu_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
public abbrev MathlibExt.Combinatorics.SimpleGraph.StronglyRegularWanted.srg_walk_eq_or_adj_mu_zero
  {V : Type*} [Fintype V] {n k ℓ : ℕ}
  {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsSRGWith n k ℓ 0)
  {v w : V} (p : G.Walk v w) : v = w ∨ G.Adj v w :=
  srg_walk_eq_or_adj_mu_zero_path h p

/--
[srg_eq_top_of_connected_mu_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
public abbrev MathlibExt.Combinatorics.SimpleGraph.StronglyRegularWanted.srg_eq_top_of_connected_mu_zero
  {V : Type*} [Fintype V] {n k ℓ : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
  (h : G.IsSRGWith n k ℓ 0) (hconn : G.Connected) : G = ⊤ :=
  srg_eq_top_of_connected_mu_zero_path h hconn

/--
[srg_sum_eq_zero_of_eigenvector](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
public abbrev MathlibExt.Combinatorics.SimpleGraph.StronglyRegularWanted.srg_sum_eq_zero_of_eigenvector
  {V : Type*} [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) {x : ℂ}
  (hx : x ≠ (k : ℂ)) {v : V → ℂ}
  (hv : (G.adjMatrix ℂ).mulVec v = x • v) : (∑ i, v i) = 0 :=
  srg_sum_eq_zero_of_eigenvector_path hreg hx hv

/--
[srg_of_one_mulVec_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
public abbrev MathlibExt.Combinatorics.SimpleGraph.StronglyRegularWanted.srg_of_one_mulVec_eq_zero
  {V : Type*} [Fintype V] {v : V → ℂ} (hv : (∑ i, v i) = 0) :
  (Matrix.of (1 : V → V → ℂ)).mulVec v = 0 :=
  srg_of_one_mulVec_eq_zero_path hv

/--
[srg_compl_mulVec_eq_neg_add](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
public abbrev MathlibExt.Combinatorics.SimpleGraph.StronglyRegularWanted.srg_compl_mulVec_eq_neg_add
  {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {x : ℂ} {v : V → ℂ} (hvsum : (∑ i, v i) = 0)
  (hv : (G.adjMatrix ℂ).mulVec v = x • v) :
  (Gᶜ.adjMatrix ℂ).mulVec v = -(v + x • v) :=
  srg_compl_mulVec_eq_neg_add_path hvsum hv

/--
[srg_eigenvector_quadratic](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
public abbrev MathlibExt.Combinatorics.SimpleGraph.StronglyRegularWanted.srg_eigenvector_quadratic
  {V : Type*} [Fintype V] {n k ℓ μ : ℕ}
  {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsSRGWith n k ℓ μ)
  {x : ℂ} (hx : x ≠ (k : ℂ)) {v : V → ℂ} (hv0 : v ≠ 0)
  (hv : (G.adjMatrix ℂ).mulVec v = x • v) :
  x² = ((ℓ : ℂ) - (μ : ℂ)) * x + ((k : ℂ) - (μ : ℂ)) :=
  srg_eigenvector_quadratic_path h hx hv0 hv

/--
[nonprincipal_eigenvalue_quadratic](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
public abbrev _root_.SimpleGraph.IsSRGWith.nonprincipal_eigenvalue_quadratic
  {V : Type*} [Fintype V] {n k ℓ μ : ℕ} {G : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableEq V] (h : G.IsSRGWith n k ℓ μ) {x : ℂ}
  (hx : x ≠ (k : ℂ))
  (hEig : Module.End.HasEigenvalue (Matrix.toLin' (G.adjMatrix ℂ)) x) :
  x² = ((ℓ : ℂ) - (μ : ℂ)) * x + ((k : ℂ) - (μ : ℂ)) :=
  nonprincipal_eigenvalue_quadratic_path h hx hEig

/--
[srg_connected_mu_zero_complete](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
public abbrev MathlibExt.Combinatorics.SimpleGraph.StronglyRegularWanted.srg_connected_mu_zero_complete
  [Fintype V]
  {n k ℓ : ℕ}
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (h : G.IsSRGWith n k ℓ 0)
  (hconn : G.Connected) :
  G = ⊤ :=
  srg_connected_mu_zero_complete_path h hconn

/--
[srg_reachable_eq_or_adj_mu_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
public abbrev MathlibExt.Combinatorics.SimpleGraph.StronglyRegularWanted.srg_reachable_eq_or_adj_mu_zero
  [Fintype V]
  {n k ℓ : ℕ}
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {v w : V}
  (h : G.IsSRGWith n k ℓ 0)
  (hre : G.Reachable v w) :
  v = w ∨ G.Adj v w :=
  srg_reachable_eq_or_adj_mu_zero_path h hre

/--
[srg_nonprincipal_eigenvalue_quadratic](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
public abbrev MathlibExt.Combinatorics.SimpleGraph.StronglyRegularWanted.srg_nonprincipal_eigenvalue_quadratic
  [Fintype V] [DecidableEq V]
  {n k ℓ μ : ℕ}
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {x : ℂ}
  (h : G.IsSRGWith n k ℓ μ)
  (hconn : G.Connected)
  (hncomp : G ≠ ⊤)
  (hx : x ≠ (k : ℂ))
  (hEig : Module.End.HasEigenvalue (Matrix.toLin' (G.adjMatrix ℂ)) x) :
  x² = ((ℓ : ℂ) - (μ : ℂ)) * x + ((k : ℂ) - (μ : ℂ)) :=
  srg_nonprincipal_eigenvalue_quadratic_path h hx hEig

/--
[_root_.SimpleGraph.IsSRGWith.adj_of_adj_of_adj_of_mu_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
public abbrev SimpleGraph_IsSRGWith_adj_of_adj_of_adj_of_mu_zero_eq
  [Fintype V]
  {n k ℓ : ℕ}
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {u v w : V}
  (h : G.IsSRGWith n k ℓ 0)
  (huv : G.Adj u v)
  (hvw : G.Adj v w)
  (huw : u ≠ w) :
  G.Adj u w :=
  SimpleGraph_IsSRGWith_adj_of_adj_of_adj_of_mu_zero_eq_path h huv hvw huw

/--
[_root_.SimpleGraph.IsSRGWith.nonprincipal_eigenvalue_quadratic](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StronglyRegular.lean)
-/
public abbrev SimpleGraph_IsSRGWith_nonprincipal_eigenvalue_quadratic_eq
  [Fintype V] [DecidableEq V]
  {n k ℓ μ : ℕ}
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {x : ℂ}
  (h : G.IsSRGWith n k ℓ μ)
  (hx : x ≠ (k : ℂ))
  (hEig : Module.End.HasEigenvalue (Matrix.toLin' (G.adjMatrix ℂ)) x) :
  x² = ((ℓ : ℂ) - (μ : ℂ)) * x + ((k : ℂ) - (μ : ℂ)) :=
  SimpleGraph_IsSRGWith_nonprincipal_eigenvalue_quadratic_eq_path h hx hEig


-- created on 2026-10-20
-- updated on 2026-12-18
