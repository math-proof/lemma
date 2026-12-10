import Lemma.Vector.SumMap_FunMul.eq.DotMapS
import Lemma.Vector.Map.eq.Replicate
import Lemma.Vector.EqReplicate_HeadD.of.IsConstant
import Lemma.Vector.SumMap_FunMul.eq.MulSumMap
open Vector List


@[path]
private lemma main
  [Add α] [MulZeroClass α] [RightDistribClass α]
  {s s' : List.Vector α n}
-- given
  (h: s is constant)
  (default : α) :
-- imply
  s' ⬝ᵥ s = s'.sum * s.headD default := by
-- proof
  have h_eq_sum := SumMap_FunMul.eq.DotMapS
    (s := s')
    (f₁ := id)
    (f₂ := fun _ => s.headD default)
  have h_eq := Eq_Replicate_HeadD.of.IsConstant h default (s := s)
  simp at h_eq_sum
  rw [Map.eq.Replicate, h_eq.symm] at h_eq_sum
  have h_eq := SumMap_FunMul.eq.MulSumMap
    (s := s')
    (f := id)
    (const := s.headD default)
  simp at h_eq
  rw [h_eq_sum.symm, h_eq]

@[path]
private lemma Fun
  [NonUnitalNonAssocSemiring α]
  {s s' : Fin n → α}
-- given
  (h : s is constant)
  (default : α) :
-- imply
  s' ⬝ᵥ s = s'.sum * s.headD default := by
-- proof
  have h_eq_sum := SumMap_FunMul.eq.DotMapS.fun s' id (fun _ => s.headD default)
  have h_eq := Eq_Replicate_HeadD.of.IsConstant.fun
    h default (s := s)
  change (s'.map fun x => x * s.headD default).sum =
    s' ⬝ᵥ (s'.map fun _ => s.headD default) at h_eq_sum
  rw [Map.eq.Replicate.fun, h_eq.symm] at h_eq_sum
  have h_mul_sum := SumMap_FunMul.eq.MulSumMap.fun s' id (s.headD default)
  change (s'.map fun x => x * s.headD default).sum = s'.sum * s.headD default at h_mul_sum
  rw [h_eq_sum.symm, h_mul_sum]


-- created on 2024-07-01
-- updated on 2026-12-10
