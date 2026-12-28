module
public import Theorem.v1.Atlas.TensorCategories.code.GrothendieckRing.Part2
public import Def.v1.Atlas.TensorCategories.code.K0Bimodule
public import Def.v1.Atlas.TensorCategories.code.GrothendieckRing
public import Instance.Ring.GrRingOfLemmas
public import Instance.SMul.GrRingOf.K0GroupLemmas
@[expose] public section
set_option maxHeartbeats 800000
open Finset FusionRing


namespace FusionRing

lemma star_eq_iff_local [DecidableEq ι] [Fintype ι]
    {R : FusionRing ι} {a b : ι} :
    a = R.star b ↔ b = R.star a := by
  constructor <;> (intro h; rw [h, R.star_star])

lemma N_cyclic_star_local [DecidableEq ι] [Fintype ι]
    {R : FusionRing ι} {i j k : ι} :
    R.N i j (R.star k) = R.N j k (R.star i) := by
  have h := R.assoc i j k R.unit
  simp only [R.duality, mul_ite, mul_one, mul_zero] at h
  have hiff : ∀ {a b : ι}, a = R.star b ↔ b = R.star a :=
    fun {a b} => star_eq_iff_local (R := R)
  simp_rw [hiff] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

lemma N_star_triple_local [DecidableEq ι] [Fintype ι]
    {R : FusionRing ι} {p j q : ι} :
    R.N (R.star p) (R.star j) (R.star q) = R.N j p q := by
  rw [N_cyclic_star_local (R := R) (i := R.star p) (j := R.star j) (k := q), R.star_star]
  have h := R.N_star_transpose (R.star j) q p
  rwa [R.star_star] at h

lemma sum_star_reparametrize_local [DecidableEq ι] [Fintype ι]
    {R : FusionRing ι} {f : ι → ℤ} :
    (univ.sum fun m => f m) = (univ.sum fun q => f (R.star q)) := by
  apply Finset.sum_equiv R.starEquiv
  · intro i; simp [Finset.mem_univ]
  · intro i _; simp [starEquiv, R.star_star]

lemma k0ActRight_one_local [DecidableEq ι] [Fintype ι]
    {R : FusionRing ι} {p : ι → ℤ} :
    R.k0ActRight p R.grOne = p := by
  funext k
  simp only [k0ActRight, grOne]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true]
  rw [R.star_unit]
  simp only [mul_unit_int, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]

lemma k0ActRight_add_left_local [DecidableEq ι] [Fintype ι]
    {R : FusionRing ι} {p₁ p₂ r : ι → ℤ} :
    R.k0ActRight (fun k => p₁ k + p₂ k) r =
      fun k => R.k0ActRight p₁ r k + R.k0ActRight p₂ r k := by
  funext k; simp only [k0ActRight]
  simp_rw [add_mul, Finset.sum_add_distrib]

lemma k0ActRight_add_right_local [DecidableEq ι] [Fintype ι]
    {R : FusionRing ι} {p r₁ r₂ : ι → ℤ} :
    R.k0ActRight p (fun k => r₁ k + r₂ k) =
      fun k => R.k0ActRight p r₁ k + R.k0ActRight p r₂ k := by
  funext k; simp only [k0ActRight]
  have h : ∀ a j, p a * (r₁ j + r₂ j) * (R.N k (R.star j) a : ℤ) =
    p a * r₁ j * (R.N k (R.star j) a : ℤ) + p a * r₂ j * (R.N k (R.star j) a : ℤ) :=
    fun _ _ => by ring
  simp_rw [h, Finset.sum_add_distrib]

lemma k0ActRight_zero_left_local [DecidableEq ι] [Fintype ι]
    {R : FusionRing ι} {r : ι → ℤ} :
    R.k0ActRight (fun _ => 0) r = fun _ => 0 := by
  funext k; simp only [k0ActRight]; simp

lemma k0ActRight_zero_right_local [DecidableEq ι] [Fintype ι]
    {R : FusionRing ι} {p : ι → ℤ} :
    R.k0ActRight p (fun _ => 0) = fun _ => 0 := by
  funext k; simp only [k0ActRight]; simp

lemma inner_sum_k0ActRight_assoc_local [DecidableEq ι] [Fintype ι]
    {R : FusionRing ι} {a j p l : ι} :
    (univ.sum fun k => (R.N k (R.star j) a : ℤ) * (R.N l (R.star p) k : ℤ)) =
      (univ.sum fun q => (R.N j p q : ℤ) * (R.N l (R.star q) a : ℤ)) := by
  simp_rw [mul_comm ((R.N _ (R.star j) a : ℤ)) _]
  have h_assoc : (univ.sum fun k => (R.N l (R.star p) k : ℤ) * (R.N k (R.star j) a : ℤ)) =
    (univ.sum fun m => (R.N (R.star p) (R.star j) m : ℤ) * (R.N l m a : ℤ)) := by
    exact_mod_cast R.assoc l (R.star p) (R.star j) a
  rw [h_assoc, sum_star_reparametrize_local]
  congr 1; ext q
  congr 1
  exact_mod_cast N_star_triple_local (R := R) (p := p) (j := j) (q := q)

lemma inner_sum_bimodule_local [DecidableEq ι] [Fintype ι]
    {R : FusionRing ι} {a j i l : ι} :
    (univ.sum fun k => (R.N k (R.star j) a : ℤ) * (R.N i k l : ℤ)) =
      (univ.sum fun b => (R.N i a b : ℤ) * (R.N l (R.star j) b : ℤ)) := by
  have h1 : ∀ k, (R.N i k l : ℤ) = (R.N (R.star i) l k : ℤ) := by
    intro k; exact_mod_cast R.N_star_transpose i k l
  simp_rw [h1, mul_comm ((R.N _ (R.star j) a : ℤ)) _]
  have h_assoc : (univ.sum fun k => (R.N (R.star i) l k : ℤ) * (R.N k (R.star j) a : ℤ)) =
    (univ.sum fun m => (R.N l (R.star j) m : ℤ) * (R.N (R.star i) m a : ℤ)) := by
    exact_mod_cast R.assoc (R.star i) l (R.star j) a
  rw [h_assoc]
  have h2 : ∀ m, (R.N (R.star i) m a : ℤ) = (R.N i a m : ℤ) := by
    intro m
    have := R.N_star_transpose (R.star i) m a
    rw [R.star_star] at this
    exact_mod_cast this
  simp_rw [h2]
  congr 1; ext b; ring

lemma k0ActRight_mul_assoc_local [DecidableEq ι] [Fintype ι]
    {R : FusionRing ι} {m s r : ι → ℤ} :
    R.k0ActRight (R.k0ActRight m s) r = R.k0ActRight m (R.grMul s r) := by
  funext l
  simp only [k0ActRight, grMul]
  simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext _; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
  congr 1; ext a; congr 1; ext j; congr 1; ext p
  trans m a * s j * r p * ∑ x, (R.N x (R.star j) a : ℤ) * (R.N l (R.star p) x : ℤ)
  · rw [Finset.mul_sum]; congr 1; ext x; ring
  trans m a * s j * r p * ∑ x, (R.N j p x : ℤ) * (R.N l (R.star x) a : ℤ)
  · rw [inner_sum_k0ActRight_assoc_local]
  · rw [Finset.mul_sum]; congr 1; ext x; ring

lemma k0_bimodule_compat_local [DecidableEq ι] [Fintype ι]
    {R : FusionRing ι} {r : ι → ℤ} {m : ι → ℤ} {s : ι → ℤ} :
    R.grMul r (R.k0ActRight m s) = R.k0ActRight (R.grMul r m) s := by
  funext l
  simp only [grMul, k0ActRight]
  simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext _; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext _; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
  congr 1; ext i; congr 1; ext a; congr 1; ext j
  trans r i * m a * s j * ∑ x, (R.N x (R.star j) a : ℤ) * (R.N i x l : ℤ)
  · rw [Finset.mul_sum]; congr 1; ext x; ring
  trans r i * m a * s j * ∑ b, (R.N i a b : ℤ) * (R.N l (R.star j) b : ℤ)
  · rw [inner_sum_bimodule_local]
  · rw [Finset.mul_sum]; congr 1; ext b; ring

end FusionRing
