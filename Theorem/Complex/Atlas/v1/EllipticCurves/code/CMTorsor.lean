module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.EllipticCurves.code.CMTorsor.Part7
public import Abbrev.Type.Type.Type
import all Def.v1.Atlas.EllipticCurves.code.CMTorsor
import all Def.v1.Atlas.EllipticCurves.code.CMTorsor.Part2
import all Def.v1.Atlas.EllipticCurves.code.CMTorsor.Part3
import all Def.v1.Atlas.EllipticCurves.code.CMTorsor.Part4
import all Def.v1.Atlas.EllipticCurves.code.CMTorsor.Part6
import all Def.v1.Atlas.EllipticCurves.code.CMTorsor.Part7
import all Def.v1.Atlas.EllipticCurves.code.ComplexMultiplication
import all Def.v1.Atlas.EllipticCurves.code.ComplexMultiplication.Part2
open FieldNormTrace FieldNormTrace.FractionalOIdeal
public section


namespace FieldNormTrace

section Quadratic

variable {D : ℤ}

/--
[norm_eq_sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem norm_eq_sq (α : ℤ√D) : α.norm = α.re ^ 2 - D * α.im ^ 2 := by
  simp only [Zsqrtd.norm_def, sq]; ring

/--
[norm_eq_mul_conj](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem norm_eq_mul_conj (α : ℤ√D) : (α.norm : ℤ√D) = α * star α :=
  Zsqrtd.norm_eq_mul_conj α

/--
[trace_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem trace_eq (α : ℤ√D) : α + star α = ↑(2 * α.re) := by
  ext <;> simp [Zsqrtd.re_star, Zsqrtd.im_star, two_mul]

/--
[trace_re](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem trace_re (α : ℤ√D) : (α + star α).re = 2 * α.re := by
  simp [Zsqrtd.re_add, Zsqrtd.re_star, two_mul]

/--
[trace_im](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem trace_im (α : ℤ√D) : (α + star α).im = 0 := by
  simp [Zsqrtd.im_add, Zsqrtd.im_star]

/--
[conj_eq_trace_sub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem conj_eq_trace_sub (α : ℤ√D) : star α = ↑(2 * α.re) - α := by
  ext <;> simp [Zsqrtd.re_star, Zsqrtd.im_star, two_mul]

/--
[mul_star_re](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem mul_star_re (α : ℤ√D) :
    (α * star α).re = α.re ^ 2 - D * α.im ^ 2 := by
  simp [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, sq]; ring

/--
[mul_star_im](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem mul_star_im (α : ℤ√D) : (α * star α).im = 0 := by
  simp [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]; ring

/--
[norm_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem norm_mul (α β : ℤ√D) : (α * β).norm = α.norm * β.norm :=
  Zsqrtd.norm_mul α β

/--
[norm_conj](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem norm_conj (α : ℤ√D) : (star α).norm = α.norm :=
  Zsqrtd.norm_conj α

/--
[norm_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem norm_nonneg (hD : D ≤ 0) (α : ℤ√D) : 0 ≤ α.norm :=
  Zsqrtd.norm_nonneg hD α

end Quadratic

end FieldNormTrace

namespace QuadraticOrder

/--
[disc_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem disc_def (t n : ℤ) : disc t n = t ^ 2 - 4 * n := by rfl

section Zsqrtd

variable {d : ℤ} (τ : ℤ√d)

/--
[traceZ_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem traceZ_eq : traceZ τ = 2 * τ.re := by rfl

/--
[discZsqrtd_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem discZsqrtd_eq : discZsqrtd τ = 4 * d * τ.im ^ 2 := by
  simp only [discZsqrtd, disc, traceZ, Zsqrtd.norm_def]
  ring

/--
[discZsqrtd_eq_sq_sub_conj_re](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem discZsqrtd_eq_sq_sub_conj_re :
    discZsqrtd τ = ((τ - star τ) * (τ - star τ)).re := by
  simp only [discZsqrtd, disc, traceZ, Zsqrtd.norm_def,
    Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul]
  ring

/--
[sq_sub_conj_im_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem sq_sub_conj_im_eq_zero :
    ((τ - star τ) * (τ - star τ)).im = 0 := by
  simp only [Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.im_sub, Zsqrtd.re_sub, Zsqrtd.im_mul]
  ring

/--
[discZsqrtd_eq_trace_sq_sub_four_norm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem discZsqrtd_eq_trace_sq_sub_four_norm :
    discZsqrtd τ = (traceZ τ) ^ 2 - 4 * (Zsqrtd.norm τ) := by
  simp only [discZsqrtd, disc]

/--
[discZsqrtd_sqrtd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem discZsqrtd_sqrtd : discZsqrtd (⟨0, 1⟩ : ℤ√d) = 4 * d := by
  simp [discZsqrtd_eq]

end Zsqrtd

end QuadraticOrder

namespace ImaginaryQuadraticDiscriminant

/--
[discriminant_decomposition_exists](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem discriminant_decomposition_exists
    (D : ℤ) (hD : IsImaginaryQuadraticDiscriminant D) :
    ∃ D_K : ℤ, ∃ u : ℤ, u ≥ 1 ∧ IsFundamentalImaginaryQuadraticDiscriminant D_K ∧ D = u ^ 2 * D_K := by
  suffices h : ∀ n : ℕ, ∀ D : ℤ, (-D).toNat = n → IsImaginaryQuadraticDiscriminant D →
    ∃ D_K : ℤ, ∃ u : ℤ, u ≥ 1 ∧ IsFundamentalImaginaryQuadraticDiscriminant D_K ∧
      D = u ^ 2 * D_K from
    h _ D rfl hD
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro D hn hD
    by_cases hfund : IsFundamentalImaginaryQuadraticDiscriminant D
    · exact ⟨D, 1, le_refl 1, hfund, by ring⟩
    · unfold IsFundamentalImaginaryQuadraticDiscriminant at hfund
      push Not at hfund
      obtain ⟨u, D', hu, hD', heq⟩ := hfund hD
      have hD'neg : D' < 0 := hD'.1
      have hDneg : D < 0 := hD.1
      have hlt : (-D').toNat < n := by
        rw [← hn]
        have hu2ge : u ^ 2 ≥ 4 := by nlinarith
        have key : -D' < -D := by nlinarith
        omega
      obtain ⟨D_K, v, hv, hfundK, heq'⟩ := ih _ hlt D' rfl hD'
      refine ⟨D_K, u * v, ?_, hfundK, ?_⟩
      · nlinarith
      · rw [heq, heq']; ring

end ImaginaryQuadraticDiscriminant

open nonZeroDivisors

namespace FractionalOIdeal

variable {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K]

open FractionalIdeal

set_option linter.unusedSectionVars false in

/--
[mul_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem mul_eq (l l' : K) (a a' : Ideal R) :
    (spanSingleton R⁰ l * (a : FractionalIdeal R⁰ K)) *
    (spanSingleton R⁰ l' * (a' : FractionalIdeal R⁰ K)) =
    spanSingleton R⁰ (l * l') * ((a * a' : Ideal R) : FractionalIdeal R⁰ K) := by
  rw [coeIdeal_mul, ← spanSingleton_mul_spanSingleton]
  ring

end FractionalOIdeal

local instance {R : Type*} [CommRing R] [Nontrivial R] [Module.Free ℤ R] : Infinite R :=
  Module.Free.infinite ℤ R

namespace NormTrace

variable {𝒪 : Type*} [CommRing 𝒪]

/--
[idealNorm_eq_card_quotient](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem idealNorm_eq_card_quotient (𝔞 : Ideal 𝒪) :
    idealNorm 𝔞 = Nat.card (𝒪 ⧸ 𝔞) :=
  Submodule.cardQuot_apply 𝔞

/--
[idealNorm_top](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem idealNorm_top : idealNorm (⊤ : Ideal 𝒪) = 1 :=
  Submodule.cardQuot_top 𝒪 𝒪

/--
[idealNorm_bot](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem idealNorm_bot [Infinite 𝒪] : idealNorm (⊥ : Ideal 𝒪) = 0 :=
  Submodule.cardQuot_bot 𝒪 𝒪

/--
[idealNorm_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem idealNorm_pos {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [Module.Free ℤ 𝒪] [Module.Finite ℤ 𝒪] (𝔞 : Ideal 𝒪) (h : 𝔞 ≠ ⊥) :
    0 < idealNorm 𝔞 := by
  rw [idealNorm, Submodule.cardQuot_apply, Nat.pos_iff_ne_zero, Nat.card_ne_zero]
  exact ⟨⟨Ideal.Quotient.mk 𝔞 0⟩, Ideal.finiteQuotientOfFreeOfNeBot 𝔞 h⟩

/--
[idealNorm_eq_absNorm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem idealNorm_eq_absNorm {𝒪 : Type*} [CommRing 𝒪]
    [IsDedekindDomain 𝒪] [Module.Free ℤ 𝒪] (𝔞 : Ideal 𝒪) :
    Ideal.absNorm 𝔞 = idealNorm 𝔞 :=
  Ideal.absNorm_apply 𝔞

end NormTrace

namespace PrincipalIdealNorm

open NormTrace

variable {𝒪 : Type*} [CommRing 𝒪] [IsDedekindDomain 𝒪]
    [Module.Free ℤ 𝒪] [Module.Finite ℤ 𝒪]

/--
[idealNorm_span_singleton_eq_natAbs_norm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem idealNorm_span_singleton_eq_natAbs_norm (α : 𝒪) :
    idealNorm (Ideal.span {α}) = (Algebra.norm ℤ α).natAbs := by
  rw [idealNorm, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton]

/--
[idealNorm_span_singleton_eq_abs_norm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem idealNorm_span_singleton_eq_abs_norm (α : 𝒪) :
    (idealNorm (Ideal.span {α}) : ℤ) = |Algebra.norm ℤ α| := by
  rw [idealNorm_span_singleton_eq_natAbs_norm]
  simp

end PrincipalIdealNorm

namespace PrincipalIdealNorm

open NormTrace NumberField

open scoped NumberField

/--
[idealNorm_principal_ringOfIntegers](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem idealNorm_principal_ringOfIntegers (K : Type*) [Field K] [NumberField K]
    (α : 𝓞 K) :
    Ideal.absNorm (Ideal.span {α}) = (Algebra.norm ℤ α).natAbs :=
  Ideal.absNorm_span_singleton α

end PrincipalIdealNorm

namespace IdealNormMultiplicativity

open NormTrace

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [Module.Free ℤ 𝒪] [Module.Finite ℤ 𝒪]

/--
[mem_span_singleton_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
lemma mem_span_singleton_mul {α : 𝒪} {𝔞 : Ideal 𝒪} {z : 𝒪}
    (hz : z ∈ Ideal.span {α} * 𝔞) : ∃ w ∈ 𝔞, z = α * w := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha b hb
    rw [Ideal.mem_span_singleton'] at ha
    obtain ⟨r, rfl⟩ := ha
    exact ⟨r * b, 𝔞.mul_mem_left r hb, by ring⟩
  · rintro _ _ ⟨wx, hwx_mem, rfl⟩ ⟨wy, hwy_mem, rfl⟩
    exact ⟨wx + wy, 𝔞.add_mem hwx_mem hwy_mem, by ring⟩

/--
[idealNorm_mul_principal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem idealNorm_mul_principal (α : 𝒪) (𝔞 : Ideal 𝒪) :
    idealNorm (Ideal.span {α} * 𝔞) = idealNorm (Ideal.span {α}) * idealNorm 𝔞 := by
  by_cases hα : α = 0
  · subst hα
    haveI : Infinite 𝒪 := Module.Free.infinite ℤ 𝒪
    have h0 : Ideal.span {(0 : 𝒪)} = ⊥ := Ideal.span_singleton_eq_bot.mpr rfl
    rw [h0, Ideal.bot_mul, idealNorm_bot, zero_mul]

  have hle : (Ideal.span {α} * 𝔞 : Ideal 𝒪) ≤ Ideal.span {α} :=
    (Ideal.mul_mono_right le_top).trans (Ideal.mul_top _).le
  have htower := Submodule.card_quotient_mul_card_quotient
    (Ideal.span {α} : Submodule 𝒪 𝒪) (↑(Ideal.span {α} * 𝔞)) hle
  simp only [idealNorm, Submodule.cardQuot_apply]
  rw [← htower, mul_comm]
  congr 1

  set P := Submodule.map (↑(Ideal.span {α} * 𝔞) : Submodule 𝒪 𝒪).mkQ
    (↑(Ideal.span {α}) : Submodule 𝒪 𝒪)
  have hmem : ∀ x : 𝒪, α * x ∈ (Ideal.span {α} : Submodule 𝒪 𝒪) :=
    fun x => Ideal.mul_mem_right x _ (Ideal.mem_span_singleton_self α)
  symm; apply Nat.card_congr
  let f : 𝒪 → P := fun x => ⟨Submodule.Quotient.mk (α * x), ⟨α * x, hmem x, rfl⟩⟩
  have hf : ∀ a b : 𝒪, a - b ∈ (𝔞 : Submodule 𝒪 𝒪) → f a = f b := by
    intro a b hab
    apply Subtype.ext
    show Submodule.Quotient.mk (α * a) = Submodule.Quotient.mk (α * b)
    rw [Submodule.Quotient.eq]
    show α * a - α * b ∈ (↑(Ideal.span {α} * 𝔞) : Submodule 𝒪 𝒪)
    rw [show α * a - α * b = α * (a - b) from by ring]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self α) hab
  let F : 𝒪 ⧸ (𝔞 : Submodule 𝒪 𝒪) → P :=
    Quotient.lift f (fun a b h => hf a b ((Submodule.quotientRel_def (p := 𝔞)).mp h))
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  ·
    intro a b hab
    induction a using Quotient.inductionOn with | _ a => ?_
    induction b using Quotient.inductionOn with | _ b => ?_
    show Quotient.mk _ a = Quotient.mk _ b
    rw [Quotient.eq]
    show (𝔞 : Submodule 𝒪 𝒪).quotientRel a b
    rw [Submodule.quotientRel_def]

    change f a = f b at hab
    have h2 := congr_arg Subtype.val hab
    simp only [f] at h2
    rw [Submodule.Quotient.eq] at h2
    change α * a - α * b ∈ (Ideal.span {α} * 𝔞 : Ideal 𝒪) at h2
    rw [show α * a - α * b = α * (a - b) from by ring] at h2
    obtain ⟨w, hw_mem, hw_eq⟩ := mem_span_singleton_mul h2
    exact (mul_left_cancel₀ hα hw_eq).symm ▸ hw_mem
  ·
    rintro ⟨q, hq⟩
    obtain ⟨y, hy_mem, hy_eq⟩ := hq

    have hy_mem' : y ∈ Ideal.span {α} := hy_mem
    rw [Ideal.mem_span_singleton'] at hy_mem'
    obtain ⟨c, rfl⟩ := hy_mem'
    refine ⟨Submodule.Quotient.mk c, ?_⟩
    show f c = ⟨q, _⟩
    apply Subtype.ext
    show Submodule.Quotient.mk (α * c) = q
    rw [show α * c = c * α from mul_comm α c]
    exact hy_eq

/--
[idealNorm_smul_eq_natAbs_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem idealNorm_smul_eq_natAbs_mul [IsDedekindDomain 𝒪] (α : 𝒪) (𝔞 : Ideal 𝒪) :
    idealNorm (Ideal.span {α} * 𝔞) = (Algebra.norm ℤ α).natAbs * idealNorm 𝔞 := by
  rw [idealNorm_mul_principal]
  congr 1
  simp only [idealNorm, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton]

end IdealNormMultiplicativity

open scoped Pointwise

namespace FractionalIdealNorm

variable {𝒪 : Type*} [CommRing 𝒪] [IsDedekindDomain 𝒪] [Module.Free ℤ 𝒪] [Module.Finite ℤ 𝒪]
variable {K : Type*} [CommRing K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]

open nonZeroDivisors

/--
[fractionalIdealNorm_eq_absNorm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem fractionalIdealNorm_eq_absNorm (𝔟 : FractionalIdeal 𝒪⁰ K) :
    fractionalIdealNorm 𝔟 = FractionalIdeal.absNorm 𝔟 :=
  (FractionalIdeal.absNorm_eq 𝔟).symm

/--
[fractionalIdealNorm_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem fractionalIdealNorm_eq (𝔟 : FractionalIdeal 𝒪⁰ K) :
    fractionalIdealNorm 𝔟 =
      (Ideal.absNorm 𝔟.num : ℚ) / |Algebra.norm ℤ (𝔟.den : 𝒪)| := by
  rfl

end FractionalIdealNorm

open Module

noncomputable section

/--
[nsmul_mem_of_card_quotient](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
lemma nsmul_mem_of_card_quotient {M : Type*} [AddCommGroup M] [Module ℤ M]
    (N : Submodule ℤ M) (x : M) :
    (Nat.card (M ⧸ N)) • x ∈ N := by
  rw [← Submodule.Quotient.mk_eq_zero]
  show N.mkQ ((Nat.card (M ⧸ N)) • x) = 0
  rw [map_nsmul]
  exact card_nsmul_eq_zero'

/--
[zsmul_mem_of_card_quotient](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
lemma zsmul_mem_of_card_quotient {M : Type*} [AddCommGroup M] [Module ℤ M]
    (N : Submodule ℤ M) (x : M) :
    (Nat.card (M ⧸ N) : ℤ) • x ∈ N := by
  rw [natCast_zsmul]
  exact nsmul_mem_of_card_quotient N x

/--
[nsmul_top_eq_pi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
lemma nsmul_top_eq_pi (n : ℤ) :
    Submodule.map (n • (LinearMap.id : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ))) ⊤ =
    Submodule.pi Set.univ (fun _ : Fin 2 => Submodule.span ℤ {n}) := by
  ext x
  simp only [Submodule.mem_map, Submodule.mem_top, true_and, LinearMap.smul_apply,
    LinearMap.id_apply, Submodule.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨y, rfl⟩ i
    exact Submodule.mem_span_singleton.mpr ⟨y i, mul_comm (y i) n⟩
  · intro h
    choose c hc using fun i => Submodule.mem_span_singleton.mp (h i)
    refine ⟨c, funext fun i => ?_⟩
    show n * c i = x i
    rw [mul_comm]; exact hc i

/--
[nat_card_int_quotient_span](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
lemma nat_card_int_quotient_span (n : ℕ) :
    Nat.card (ℤ ⧸ Submodule.span ℤ {(n : ℤ)}) = n := by
  change Nat.card (ℤ ⧸ Ideal.span {(n : ℤ)}) = n
  rw [Nat.card_congr (Int.quotientSpanEquivZMod (n : ℤ)).toEquiv]
  simp [Int.natAbs_natCast, Nat.card_zmod]

/--
[nat_card_quotient_nsmul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
lemma nat_card_quotient_nsmul (n : ℕ) :
    Nat.card ((Fin 2 → ℤ) ⧸
      (Submodule.map ((n : ℤ) • (LinearMap.id : (Fin 2 → ℤ) →ₗ[ℤ] _)) ⊤)) = n ^ 2 := by
  rw [nsmul_top_eq_pi]
  rw [Nat.card_congr (Submodule.quotientPi _).toEquiv, Nat.card_pi]
  simp only [nat_card_int_quotient_span, Finset.prod_const, Finset.card_fin]

/--
[nsmul_le_of_card_quotient](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
lemma nsmul_le_of_card_quotient (N : Submodule ℤ (Fin 2 → ℤ)) (n : ℕ)
    (hindex : Nat.card ((Fin 2 → ℤ) ⧸ N) = n) :
    Submodule.map ((n : ℤ) • (LinearMap.id : (Fin 2 → ℤ) →ₗ[ℤ] _)) ⊤ ≤ N := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
  show (n : ℤ) • y ∈ N
  rw [← hindex]
  exact zsmul_mem_of_card_quotient N y

/--
[sublattice_index_nsmul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem sublattice_index_nsmul (N : Submodule ℤ (Fin 2 → ℤ)) (n : ℕ) (hn : 0 < n)
    (hindex : Nat.card ((Fin 2 → ℤ) ⧸ N) = n) :
    Nat.card ↥(Submodule.map
      (Submodule.map ((n : ℤ) • (LinearMap.id : (Fin 2 → ℤ) →ₗ[ℤ] _)) ⊤).mkQ N) = n := by
  set nM := Submodule.map ((n : ℤ) • (LinearMap.id : (Fin 2 → ℤ) →ₗ[ℤ] _)) ⊤
  have hle : nM ≤ N := nsmul_le_of_card_quotient N n hindex
  have htower := Submodule.card_quotient_mul_card_quotient N nM hle
  rw [hindex, nat_card_quotient_nsmul] at htower
  have hn' : n ≠ 0 := by omega
  have : Nat.card ↥(Submodule.map nM.mkQ N) * n = n * n := by rw [htower]; ring
  exact mul_right_cancel₀ hn' this

end

namespace ComplexLattice

open Pointwise

/--
[endomorphismRing_eq_of_homothetic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem endomorphismRing_eq_of_homothetic {L L' : ComplexLattice}
    (h : IsHomothetic L L') : L'.endomorphismRing = L.endomorphismRing := by
  obtain ⟨c, hc, hcL⟩ := h
  ext α
  simp only [Subring.mem_mk, endomorphismRing]
  constructor
  ·
    intro hα z hz
    have hcz : c * z ∈ L'.lattice.toAddSubgroup := by
      show c • z ∈ (L'.lattice : Set ℂ)
      rw [hcL]
      exact Set.smul_mem_smul_set hz
    have hacv := hα (c * z) hcz
    rw [show α * (c * z) = c * (α * z) from by ring] at hacv
    change c • (α * z) ∈ (L'.lattice : Set ℂ) at hacv
    rw [hcL, Set.mem_smul_set_iff_inv_smul_mem₀ hc] at hacv
    simp only [smul_eq_mul, inv_mul_cancel_left₀ hc] at hacv
    exact hacv
  ·
    intro hα z hz
    have hz' : z ∈ (L'.lattice : Set ℂ) := hz
    rw [hcL, Set.mem_smul_set] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    show α * (c • w) ∈ (L'.lattice : Set ℂ)
    rw [hcL]
    simp only [smul_eq_mul]
    rw [show α * (c * w) = c * (α * w) from by ring]
    exact Set.smul_mem_smul_set (hα w hw)

/--
[IsProperIdeal.of_homothetic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem IsProperIdeal.of_homothetic {𝒪 : Subring ℂ} {L L' : ComplexLattice}
    (hL : IsProperIdeal 𝒪 L) (hom : IsHomothetic L L') : IsProperIdeal 𝒪 L' := by
  unfold IsProperIdeal at *
  rw [endomorphismRing_eq_of_homothetic hom, hL]

/--
[isProperIdeal_iff_of_homothetic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem isProperIdeal_iff_of_homothetic {𝒪 : Subring ℂ} {L L' : ComplexLattice}
    (hom : IsHomothetic L L') : IsProperIdeal 𝒪 L ↔ IsProperIdeal 𝒪 L' := by
  unfold IsProperIdeal
  rw [endomorphismRing_eq_of_homothetic hom]

end ComplexLattice

namespace ImagQuadDiscriminant

open ImaginaryQuadraticDiscriminant

/--
[sq_mod_four_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
lemma sq_mod_four_iff (t : ℤ) :
    (t % 2 = 0 ∧ t ^ 2 % 4 = 0) ∨ (t % 2 = 1 ∧ t ^ 2 % 4 = 1) := by
  rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with h | h
  · left; exact ⟨h, by
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h; subst hk; ring_nf; omega⟩
  · right; refine ⟨h, ?_⟩
    have ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (show (t - 1) % 2 = 0 by omega)
    have : t = 2 * k + 1 := by omega
    subst this; ring_nf; omega

/--
[mod_two_eq_of_sq_mod_four_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
lemma mod_two_eq_of_sq_mod_four_eq {t₁ t₂ : ℤ} (h : t₁ ^ 2 % 4 = t₂ ^ 2 % 4) :
    t₁ % 2 = t₂ % 2 := by
  rcases sq_mod_four_iff t₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
  rcases sq_mod_four_iff t₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
  omega

/--
[trace_parity_eq_of_disc_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
lemma trace_parity_eq_of_disc_eq {t₁ n₁ t₂ n₂ : ℤ}
    (heq : t₁ ^ 2 - 4 * n₁ = t₂ ^ 2 - 4 * n₂) :
    t₁ % 2 = t₂ % 2 :=
  mod_two_eq_of_sq_mod_four_eq (by omega)

/--
[existence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem existence (D : ℤ) (hD : IsImaginaryQuadraticDiscriminant D) :
    ∃ 𝒪 : ImaginaryQuadraticOrder, 𝒪.discriminant = D := by
  obtain ⟨hlt, hmod⟩ := hD
  rcases hmod with h0 | h1
  ·
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
    exact ⟨⟨0, -k, by omega, Or.inl (by omega)⟩, by
      simp [ImaginaryQuadraticOrder.discriminant]; omega⟩
  ·
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (show (1 - D) % 4 = 0 by omega)
    exact ⟨⟨1, k, by omega, Or.inr (by omega)⟩, by
      simp [ImaginaryQuadraticOrder.discriminant]; omega⟩

/--
[uniqueness](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem uniqueness (𝒪₁ 𝒪₂ : ImaginaryQuadraticOrder)
    (hD : 𝒪₁.discriminant = 𝒪₂.discriminant) :
    𝒪₁.SameOrder 𝒪₂ :=
  ⟨hD, trace_parity_eq_of_disc_eq (by
    simp only [ImaginaryQuadraticOrder.discriminant] at hD; exact hD)⟩

/--
[orderFromDecomposition_disc](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem orderFromDecomposition_disc {D : ℤ}
    (dec : ImaginaryQuadraticDiscriminantDecomposition D) :
    (orderFromDecomposition dec).discriminant = D := by
  simp only [orderFromDecomposition, ImaginaryQuadraticOrder.discriminant]
  rcases dec.hD_K.1.2 with h0 | h1
  · simp only [h0, ↑reduceIte]
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
    have hk_eq : dec.D_K / 4 = k := by omega
    rw [hk_eq]
    nlinarith [dec.hD, hk]
  · have h0f : ¬(dec.D_K % 4 = 0) := by omega
    simp only [h0f, ↑reduceIte]
    obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero (show (dec.D_K - 1) % 4 = 0 by omega)
    have hm_eq : (dec.D_K - 1) / 4 = m := by omega
    rw [hm_eq]
    nlinarith [dec.hD]

/--
[maximalOrder_disc](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem maximalOrder_disc (D_K : ℤ)
    (hfund : IsFundamentalImaginaryQuadraticDiscriminant D_K) :
    (maximalOrder D_K hfund).discriminant = D_K := by
  simp only [maximalOrder, ImaginaryQuadraticOrder.discriminant]
  rcases hfund.1.2 with h0 | h1
  · simp only [h0, ↑reduceIte]
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
    have : D_K / 4 = k := by omega
    rw [this]; nlinarith [hk]
  · have h0f : ¬(D_K % 4 = 0) := by omega
    simp only [h0f, ↑reduceIte]
    obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero (show (D_K - 1) % 4 = 0 by omega)
    have : (D_K - 1) / 4 = m := by omega
    rw [this]; nlinarith

/--
[conductor_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem conductor_eq {D : ℤ}
    (dec : ImaginaryQuadraticDiscriminantDecomposition D) :
    (orderFromDecomposition dec).discriminant =
      dec.u ^ 2 * (maximalOrder dec.D_K dec.hD_K).discriminant := by
  rw [orderFromDecomposition_disc, maximalOrder_disc]
  exact dec.hD

/--
[exists_unique_order](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem exists_unique_order (D : ℤ) (hD : IsImaginaryQuadraticDiscriminant D) :
    ∃ (u D_K : ℤ), u ≥ 1 ∧ IsFundamentalImaginaryQuadraticDiscriminant D_K ∧
      D = u ^ 2 * D_K ∧
      ∃ (𝒪_K : ImaginaryQuadraticOrder), 𝒪_K.discriminant = D_K ∧
      ∃ (𝒪 : ImaginaryQuadraticOrder), 𝒪.discriminant = D ∧
        𝒪.discriminant = u ^ 2 * 𝒪_K.discriminant ∧
        (∀ 𝒪' : ImaginaryQuadraticOrder, 𝒪'.discriminant = D → 𝒪.SameOrder 𝒪') := by
  obtain ⟨D_K, u, hu, hfund, hdecomp⟩ := discriminant_decomposition_exists D hD
  let dec : ImaginaryQuadraticDiscriminantDecomposition D := ⟨u, D_K, hu, hfund, hdecomp⟩
  refine ⟨u, D_K, hu, hfund, hdecomp, maximalOrder D_K hfund, maximalOrder_disc D_K hfund,
    orderFromDecomposition dec, orderFromDecomposition_disc dec, ?_, fun 𝒪' h𝒪' =>
      uniqueness _ 𝒪' ((orderFromDecomposition_disc dec).trans h𝒪'.symm)⟩
  rw [orderFromDecomposition_disc dec, maximalOrder_disc]
  exact hdecomp

/--
[conductor_is_lattice_index](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem conductor_is_lattice_index {D : ℤ}
    (dec : ImaginaryQuadraticDiscriminantDecomposition D) :
    (orderFromDecomposition dec).IsSuborderOfIndex (maximalOrder dec.D_K dec.hD_K) dec.u := by
  refine ⟨dec.hu, by rw [orderFromDecomposition_disc, maximalOrder_disc]; exact dec.hD, ?_⟩

  simp only [orderFromDecomposition, maximalOrder]
  rcases dec.hD_K.1.2 with h0 | h1
  ·
    simp only [h0, ↑reduceIte]
    exact ⟨0, by ring⟩
  ·
    have h0f : ¬(dec.D_K % 4 = 0) := by omega
    simp only [h0f, ↑reduceIte]
    exact ⟨0, by ring⟩

/--
[exists_unique_order_conductor_index](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem exists_unique_order_conductor_index (D : ℤ)
    (hD : IsImaginaryQuadraticDiscriminant D) :
    ∃ (u D_K : ℤ) (𝒪_K 𝒪 : ImaginaryQuadraticOrder),
      u ≥ 1 ∧ IsFundamentalImaginaryQuadraticDiscriminant D_K ∧
      𝒪_K.discriminant = D_K ∧ 𝒪.discriminant = D ∧
      𝒪.IsSuborderOfIndex 𝒪_K u ∧
      (∀ 𝒪' : ImaginaryQuadraticOrder, 𝒪'.discriminant = D → 𝒪.SameOrder 𝒪') := by
  obtain ⟨D_K, u, hu, hfund, hdecomp⟩ := discriminant_decomposition_exists D hD
  let dec : ImaginaryQuadraticDiscriminantDecomposition D := ⟨u, D_K, hu, hfund, hdecomp⟩
  refine ⟨u, D_K, maximalOrder D_K hfund, orderFromDecomposition dec,
    hu, hfund, maximalOrder_disc D_K hfund, orderFromDecomposition_disc dec,
    conductor_is_lattice_index dec, fun 𝒪' h𝒪' =>
      uniqueness _ 𝒪' ((orderFromDecomposition_disc dec).trans h𝒪'.symm)⟩

end ImagQuadDiscriminant

namespace ProperIdealInvertible

open FractionalIdeal

section General

variable {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K]

omit [IsDomain R] [IsFractionRing R K] in

/--
[algebraMap_range_subset_idealOrder](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem algebraMap_range_subset_idealOrder (I : FractionalIdeal R⁰ K) :
    Set.range (algebraMap R K) ⊆ idealOrder I := by
  rintro x ⟨r, rfl⟩ y hy
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  exact Submodule.smul_mem _ r hy

omit [IsDomain R] [IsFractionRing R K] in

/--
[isProper_iff_order_subset](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem isProper_iff_order_subset (I : FractionalIdeal R⁰ K) :
    IsProper I ↔ idealOrder I ⊆ Set.range (algebraMap R K) :=
  ⟨fun h => h ▸ le_refl _, fun h => le_antisymm h (algebraMap_range_subset_idealOrder I)⟩

set_option linter.unusedSectionVars false in

/--
[idealOrder_mul_unit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
lemma idealOrder_mul_unit (u : (FractionalIdeal R⁰ K)ˣ) (I : FractionalIdeal R⁰ K) :
    idealOrder ((u : FractionalIdeal R⁰ K) * I) = idealOrder I := by
  ext x
  simp only [idealOrder, Set.mem_setOf_eq]
  rw [show (∀ y ∈ ((↑u * I : FractionalIdeal R⁰ K) : Submodule R K),
        x * y ∈ ((↑u * I : FractionalIdeal R⁰ K) : Submodule R K)) ↔
      spanSingleton R⁰ x * (↑u * I) ≤ ↑u * I
    from spanSingleton_mul_le_iff.symm]
  rw [show (∀ y ∈ (I : Submodule R K), x * y ∈ (I : Submodule R K)) ↔
      spanSingleton R⁰ x * I ≤ I
    from spanSingleton_mul_le_iff.symm]
  constructor
  · intro h
    have hcomm : spanSingleton R⁰ x * (↑u * I) = ↑u * (spanSingleton R⁰ x * I) := by ring
    rw [hcomm] at h
    have h1 : ↑u⁻¹ * (↑u * (spanSingleton R⁰ x * I)) ≤ ↑u⁻¹ * (↑u * I) :=
      mul_le_mul_of_nonneg_left h (FractionalIdeal.zero_le _)
    simp only [← mul_assoc] at h1
    have h2 : (↑u⁻¹ : FractionalIdeal R⁰ K) * ↑u = 1 := by exact_mod_cast u.inv_mul
    rw [h2, one_mul, one_mul] at h1
    exact h1
  · intro h
    have hcomm : spanSingleton R⁰ x * (↑u * I) = ↑u * (spanSingleton R⁰ x * I) := by ring
    rw [hcomm]
    exact mul_le_mul_of_nonneg_left h (FractionalIdeal.zero_le _)

set_option linter.unusedSectionVars false in

/--
[isProper_mul_unit_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
lemma isProper_mul_unit_iff (u : (FractionalIdeal R⁰ K)ˣ) (I : FractionalIdeal R⁰ K) :
    IsProper ((u : FractionalIdeal R⁰ K) * I) ↔ IsProper I := by
  unfold IsProper
  rw [idealOrder_mul_unit]

omit [IsDomain R] in

/--
[isProper_of_isUnit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem isProper_of_isUnit (I : FractionalIdeal R⁰ K) (hI : IsUnit I) :
    IsProper I := by
  rw [isProper_iff_order_subset]
  intro x hx
  obtain ⟨u, rfl⟩ := hI
  have h1 : spanSingleton R⁰ x * ↑u ≤ ↑u := by
    rw [FractionalIdeal.mul_le]
    intro a ha b hb
    rw [FractionalIdeal.mem_spanSingleton] at ha
    obtain ⟨c, rfl⟩ := ha
    exact (Algebra.smul_mul_assoc c x b) ▸ Submodule.smul_mem _ c (hx b hb)
  have h2 : spanSingleton R⁰ x * ↑u * ↑u⁻¹ ≤ ↑u * ↑u⁻¹ :=
    mul_le_mul_of_nonneg_right h1 (FractionalIdeal.zero_le _)
  rw [mul_assoc, u.mul_inv, mul_one] at h2
  rw [FractionalIdeal.spanSingleton_le_iff_mem, FractionalIdeal.mem_one_iff] at h2
  exact h2.elim (fun r hr => ⟨r, hr⟩)

end General

section Quadratic

variable {d : ℤ}

/--
[mem_conjIdeal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem mem_conjIdeal {I : Ideal (ℤ√d)} {x : ℤ√d} (hx : x ∈ I) :
    star x ∈ conjIdeal I :=
  Ideal.mem_map_of_mem _ hx

/--
[conjIdeal_conjIdeal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem conjIdeal_conjIdeal (I : Ideal (ℤ√d)) :
    conjIdeal (conjIdeal I) = I := by
  simp only [conjIdeal, Ideal.map_map]
  have : (starRingEnd (ℤ√d)).comp (starRingEnd (ℤ√d)) = RingHom.id _ := by ext <;> simp
  rw [this, Ideal.map_id]

/--
[isUnit_coeIdeal_of_mul_eq_span](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
lemma isUnit_coeIdeal_of_mul_eq_span [IsDomain (ℤ√d)]
    (K' : Type*) [Field K'] [Algebra (ℤ√d) K'] [IsFractionRing (ℤ√d) K']
    (J J' : Ideal (ℤ√d)) (n : ℤ√d) (hn : n ≠ 0)
    (h : J * J' = Ideal.span {n}) :
    IsUnit ((J : FractionalIdeal (ℤ√d)⁰ K')) := by
  have h1 : (J : FractionalIdeal (ℤ√d)⁰ K') * ↑J' =
      spanSingleton (ℤ√d)⁰ ((algebraMap (ℤ√d) K') n) := by
    rw [← coeIdeal_mul, h, coeIdeal_span_singleton]
  have hn' : (algebraMap (ℤ√d) K') n ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ℤ√d) K')).mpr hn
  set inv := spanSingleton (ℤ√d)⁰ ((algebraMap (ℤ√d) K') n)⁻¹ *
    (↑J' : FractionalIdeal (ℤ√d)⁰ K')
  have h2 : (J : FractionalIdeal (ℤ√d)⁰ K') * inv = 1 := by
    calc (J : FractionalIdeal (ℤ√d)⁰ K') * inv
        = (↑J : FractionalIdeal (ℤ√d)⁰ K') * ↑J' *
          spanSingleton (ℤ√d)⁰ ((algebraMap (ℤ√d) K') n)⁻¹ := by ring
      _ = spanSingleton (ℤ√d)⁰ ((algebraMap (ℤ√d) K') n) *
          spanSingleton (ℤ√d)⁰ ((algebraMap (ℤ√d) K') n)⁻¹ := by rw [h1]
      _ = 1 := by
          rw [spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hn', spanSingleton_one]
  have h3 : inv * (J : FractionalIdeal (ℤ√d)⁰ K') = 1 := by rw [mul_comm]; exact h2
  exact ⟨⟨↑J, inv, h2, h3⟩, rfl⟩

end Quadratic

end ProperIdealInvertible

namespace IdealClassGroup

open nonZeroDivisors FractionalIdeal

section ImaginaryQuadratic

open ProperIdealInvertible

variable {d : ℤ}

/--
[isProper_of_isUnit_quadratic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem isProper_of_isUnit_quadratic
    {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K]
    (I : FractionalIdeal R⁰ K) (hI : IsUnit I) :
    IsProper I :=
  isProper_of_isUnit I hI

end ImaginaryQuadratic

section ClassGroupQuotientEquiv

open ComplexLattice

variable (𝒪 : Subring ℂ) [IsDomain 𝒪]

/--
[cl_is_commGroup_imagQuad](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem cl_is_commGroup_imagQuad
    (h𝒪 : IsImagQuadOrder 𝒪) :
    Nonempty (CommGroup (ComplexLattice.IdealClassGroup 𝒪)) :=
  by
    -- The migrated ComplexMultiplication module lacks IdealClassGroup.commGroup.
    sorry

end ClassGroupQuotientEquiv

end IdealClassGroup

namespace IdealTorsion

variable {𝒪 : Type*} [CommRing 𝒪]
variable {E : Type*} [AddCommGroup E] [Module 𝒪 E]

/--
[mem_idealTorsion_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem mem_idealTorsion_iff (𝔞 : Ideal 𝒪) (P : E) :
    P ∈ idealTorsion 𝔞 ↔ ∀ α ∈ 𝔞, α • P = 0 :=
  Iff.rfl

/--
[idealTorsion_eq_torsionBySet](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem idealTorsion_eq_torsionBySet (𝔞 : Ideal 𝒪) :
    idealTorsion (E := E) 𝔞 = Submodule.torsionBySet 𝒪 E (𝔞 : Set 𝒪) := by
  ext P
  simp only [mem_idealTorsion_iff, Submodule.mem_torsionBySet_iff, SetLike.coe_sort_coe,
    Subtype.forall]

end IdealTorsion

namespace CMTorsorAction

open IdealTorsion NormTrace

variable {𝒪 : Type*} [CommRing 𝒪]

/--
[CMIsogenyData.toLinearMap_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem CMIsogenyData.toLinearMap_surjective {𝔟 𝔞 : Ideal 𝒪} (φ : CMIsogenyData 𝒪 𝔟 𝔞) :
    Function.Surjective φ.toLinearMap := by
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨Submodule.Quotient.mk y, rfl⟩

/--
[CMIsogenyData.ker_toLinearMap](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem CMIsogenyData.ker_toLinearMap {𝔟 𝔞 : Ideal 𝒪} (φ : CMIsogenyData 𝒪 𝔟 𝔞) :
    LinearMap.ker φ.toLinearMap =
      Submodule.map (𝔟 : Submodule 𝒪 𝒪).mkQ (φ.targetIdeal : Submodule 𝒪 𝒪) := by
  unfold CMIsogenyData.toLinearMap
  rw [Submodule.ker_mapQ]
  simp only [Submodule.comap_id]

/--
[degIsogeny_eq_idealNorm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem degIsogeny_eq_idealNorm {𝔟 𝔞 : Ideal 𝒪}
    [IsDedekindDomain 𝒪] [Module.Free ℤ 𝒪] [Module.Finite ℤ 𝒪]
    (φ : CMIsogenyData 𝒪 𝔟 𝔞)
    (h𝔠_ne : φ.targetIdeal ≠ ⊥) :
    degIsogeny φ = idealNorm 𝔞 := by
  unfold degIsogeny idealNorm
  rw [φ.ker_toLinearMap]

  have h3 := Submodule.card_quotient_mul_card_quotient
    (φ.targetIdeal : Submodule 𝒪 𝒪) (𝔟 : Submodule 𝒪 𝒪) φ.le_target

  have hcm := cardQuot_mul 𝔞 φ.targetIdeal
  rw [φ.ideal_mul_target_eq] at hcm
  simp only [Submodule.cardQuot_apply] at hcm
  rw [hcm] at h3

  have hfin : Finite (𝒪 ⧸ φ.targetIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot φ.targetIdeal h𝔠_ne
  have h𝔠_pos : 0 < Nat.card (𝒪 ⧸ (φ.targetIdeal : Submodule 𝒪 𝒪)) := by
    rw [Nat.card_pos_iff]
    exact ⟨inferInstance, inferInstance⟩
  exact mul_right_cancel₀ (Nat.pos_iff_ne_zero.mp h𝔠_pos) h3

end CMTorsorAction

namespace CMIdealIsogeny

open CMTorsorAction NormTrace

variable {𝒪 : Type*} [CommRing 𝒪]

/--
[isogeny_degree_eq_idealNorm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMTorsor.lean)
-/
theorem isogeny_degree_eq_idealNorm {𝔟 𝔞 : Ideal 𝒪}
    [IsDedekindDomain 𝒪] [Module.Free ℤ 𝒪] [Module.Finite ℤ 𝒪]
    (φ : CMIsogenyData 𝒪 𝔟 𝔞)
    (h𝔠_ne : φ.targetIdeal ≠ ⊥) :
    degIsogeny φ = idealNorm 𝔞 :=
  degIsogeny_eq_idealNorm φ h𝔠_ne

end CMIdealIsogeny
