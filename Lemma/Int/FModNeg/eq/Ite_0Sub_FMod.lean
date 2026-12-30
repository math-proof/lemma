import Lemma.Int.Any_Eq_Mul.EqFmod
import Lemma.Int.Neg.is.Eq
import Lemma.Int.NegMul.eq.MulNeg
import Lemma.Int.EqFmod.Any_Eq_Mul
import Lemma.Int.Any_Eq_AddMul.EqFmod
import Lemma.Int.FloorAdd.eq.Add_Floor
import Lemma.Nat.MulAdd.eq.AddMulS
import Lemma.Int.Sub_Add.eq.SubSub
import Lemma.Int.Sub.is.Eq
import Lemma.Int.FDivNegFmod.eq.Neg1.Ne_0.NeFmod
open Bool Int Nat Rat


@[path]
private lemma main
  {n d : ℤ} :
-- imply
  (-n).fmod d =
    if n.fmod d = 0 then
      0
    else
      d - n.fmod d := by
-- proof
  split_ifs with h
  ·
    have := Any_Eq_Mul.EqFmod h
    let ⟨k, h⟩ := this
    have := Neg.of.Eq h
    rw [NegMul.eq.MulNeg] at this
    have : ∃ k, -n = k * d := by
      use -k
    apply EqFmod.Any_Eq_Mul this
  ·
    denote h_r : n.fmod d = r
    have h_Any := Any_Eq_AddMul.EqFmod h_r
    let ⟨q, h_Eq⟩ := h_Any
    rw [h_r] at h
    have h := Ne.of.NotEq h
    rw [h_r]
    rw [FMod.eq.Sub_MulFDiv]
    rw [h_Eq]
    rw [FDiv.eq.FloorDiv (α := ℚ)]
    rw [NegAdd.eq.SubNeg]
    rw [CoeSub.eq.SubCoeS]
    rw [DivSub.eq.SubDivS]
    simp
    if h_d : d = 0 then
      simp_all
    else
      have h_d := Ne.of.NotEq h_d
      rw [NegMul.eq.MulNeg (b := (d : ℚ))]
      rw [EqDivMul.of.Ne_0 (NeCoeS.of.Ne h_d)]
      rw [Sub.eq.Add_Neg (a := -(q : ℚ))]
      norm_cast
      rw [FloorAdd.eq.Add_Floor]
      rw [MulAdd.eq.AddMulS]
      rw [Sub_Add.eq.SubSub]
      ring_nf
      apply Sub.of.Eq
      simp
      rw [DivInt.eq.Div]
      rw [FloorDiv.eq.FDiv]
      rw [← h_r]
      rw [← h_r] at h
      have h_Eq := FDivNegFmod.eq.Neg1.Ne_0.NeFmod h h_d
      rw [h_Eq]
      ring


-- created on 2025-03-30
-- updated on 2025-05-04
