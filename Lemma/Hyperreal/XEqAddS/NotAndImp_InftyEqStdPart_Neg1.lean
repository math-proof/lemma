import Lemma.Hyperreal.InfiniteDiv.NotInfinitesimal.Infinitesimal
import Lemma.Hyperreal.EqSt_0.of.NotInfinite.Infinite
import Lemma.Hyperreal.Infinite.is.InfiniteSub.NotInfinite
import Lemma.Hyperreal.Infinitesimal.EqStdPart_0.NotInfinite
import Lemma.Hyperreal.Infinite.Infinite.InfiniteDiv
import Lemma.Hyperreal.NotInfiniteMul.of.NotInfinite.NotInfinite
import Lemma.Hyperreal.Infinite.NotInfinitesimal.InfiniteDiv
import Lemma.Hyperreal.StdPartAdd.eq.Add_StdPart.NotInfinite
import Lemma.Hyperreal.St.of.XEq
import Lemma.Hyperreal.Infinitesimal.of.InfinitesimalAdd.Infinitesimal
import Lemma.Hyperreal.StdPartDiv.eq.Neg1.is.ImpDiv_Add.Ne_Neg
import Lemma.Hyperreal.NotInfinitesimal.NeStdPart_0
import Lemma.Nat.EqAdd0
import Lemma.Rat.DivMul.eq.Mul_Div
import Lemma.Rat.DivNeg.eq.NegDiv
import Lemma.Rat.Div_Neg.eq.NegDiv
import Lemma.Int.Eq_Neg.EqAdd
import Lemma.Hyperreal.Ne_0.NotInfinitesimal
open Hyperreal Nat Rat Int ArchimedeanClass
set_option maxHeartbeats 500000


@[path]
private lemma main
  {a b x y : ℝ*}
-- given
  (h_and : ¬((b → ∞) ∧ stdPart (b / y) = -1))
  (h₀ : a ≈ b)
  (h₁ : x ≈ y) :
-- imply
  a + x ≈ b + y := by
-- proof
  have h_or : ¬((b → ∞) ∧ y → ∞ ∧ (b + y = 0 ∨ ((b / (b + y)) → ∞) ∨ (y / (b + y)) → ∞)) := by
    intro ⟨h_b, h_y, h_bad⟩
    refine h_and ⟨h_b, ?_⟩
    if h_eq : b = -y then
      rw [h_eq, DivNeg.eq.NegDiv, Div.eq.One.of.Ne_0 (Ne_0.Infinite h_y)]
      simp
    else
      obtain h_by | h_div_by | h_div_yb := h_bad
      ·
        exact (h_eq (Eq_Neg.EqAdd h_by)).elim
      ·
        exact StdPartDiv.eq.Neg1.ImpDiv_Add.Ne_Neg.left h_b h_eq h_div_by
      ·
        exact StdPartDiv.eq.Neg1.ImpDiv_Add.Ne_Neg h_y h_eq h_div_yb
  apply XEq.of.OrAndS
  obtain ⟨ha, hb⟩ | ⟨hab, hb⟩ := OrAndS.of.XEq h₀
  ·
    obtain ⟨hx, hy⟩ | ⟨hxy, hy⟩ := OrAndS.of.XEq h₁
    ·
      left
      exact ⟨InfinitesimalAdd.Infinitesimal.Infinitesimal ha hx, InfinitesimalAdd.Infinitesimal.Infinitesimal hb hy⟩
    ·
      if h : b + y = 0 then
        exfalso
        have : y → 0 := by
          rw [show y = b + y - b by ring, h]
          simpa using hb
        exact hy this
      else
        right
        have hyb := NotInfinitesimalAdd.of.NotInfinitesimal.Infinitesimal hy hb
        constructor
        ·
          rw [Div.eq.DivDivS.of.Ne_0 (Ne_0.NotInfinitesimal hy)]
          rw [DivAdd.eq.AddDivS]
          conv =>
            pattern (b + y) / y
            rw [DivAdd.eq.AddDivS]
          rw [Div.eq.One.of.Ne_0 (by grind)]
          have hay := InfinitesimalDiv.NotInfinitesimal.Infinitesimal ha hy
          have hby := InfinitesimalDiv.NotInfinitesimal.Infinitesimal hb hy
          have h_st_ay := EqSt_0.of.Infinitesimal hay
          have h_st_xy := EqStdPart hxy
          have h_st_by := EqSt_0.of.Infinitesimal hby
          have h_eq : stdPart ((a / y + x / y) / (b / y + 1)) = (stdPart (a / y) + stdPart (x / y)) / (stdPart (b / y) + 1) := by
            rw [StdPartDiv.eq.DivStdPartS.NotInfinitesimal.NotInfinite]
            ·
              rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite (NotInfinite.Infinitesimal hay) (NotInfinite.NeStdPart_0 (by grind))]
              rw [show (1 : ℝ*) = (1 : ℝ) by rfl]
              rw [StdPartAdd.eq.AddStdPart.NotInfinite (NotInfinite.Infinitesimal hby)]
            ·
              apply NotInfinite.NeStdPart_0
              rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite (NotInfinite.Infinitesimal hay) (NotInfinite.NeStdPart_0 (by grind))]
              simp [h_st_ay, h_st_xy]
            ·
              apply NotInfinitesimal.NeStdPart_0
              rw [show (1 : ℝ*) = (1 : ℝ) by rfl]
              rw [StdPartAdd.eq.AddStdPart.NotInfinite (NotInfinite.Infinitesimal hby)]
              simp [h_st_by]
          apply InfinitesimalSub.EqStdPart.NotInfinite
          ·
            by_contra! h
            have h := EqStdPart_0 h
            simp [h_eq, h_st_ay, h_st_by, h_st_xy] at h
          ·
            simp [h_eq, h_st_ay, h_st_by, h_st_xy]
        ·
          exact hyb
  ·
    obtain ⟨hx, hy⟩ | ⟨hxy, hy⟩ := OrAndS.of.XEq h₁
    ·
      if h : b + y = 0 then
        exfalso
        have : b → 0 := by
          rw [show b = b + y - y by ring, h]
          simpa using hy
        exact hb this
      else
        right
        constructor
        ·
          rw [Div.eq.DivDivS.of.Ne_0 (Ne_0.NotInfinitesimal hb)]
          rw [DivAdd.eq.AddDivS]
          conv =>
            pattern (b + y) / b
            rw [DivAdd.eq.AddDivS]
          rw [Div.eq.One.of.Ne_0 (Ne_0.NotInfinitesimal hb)]
          conv =>
            pattern (1 + y / b)
            rw [show 1 + y / b = y / b + 1 by ring]
          have hax := InfinitesimalDiv.NotInfinitesimal.Infinitesimal hx hb
          have hxyb := InfinitesimalDiv.NotInfinitesimal.Infinitesimal hy hb
          have h_st_ab := EqStdPart hab
          have h_st_xb := EqSt_0.of.Infinitesimal hax
          have h_st_yb := EqSt_0.of.Infinitesimal hxyb
          have h_eq : stdPart ((a / b + x / b) / (y / b + 1)) = (stdPart (a / b) + stdPart (x / b)) / (stdPart (y / b) + 1) := by
            rw [StdPartDiv.eq.DivStdPartS.NotInfinitesimal.NotInfinite]
            ·
              rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite (NotInfinite.NeStdPart_0 (by simp [h_st_ab])) (NotInfinite.Infinitesimal hax)]
              rw [show (1 : ℝ*) = (1 : ℝ) by rfl]
              rw [StdPartAdd.eq.AddStdPart.NotInfinite (NotInfinite.Infinitesimal hxyb)]
            ·
              apply NotInfinite.NeStdPart_0
              rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite (NotInfinite.NeStdPart_0 (by simp [h_st_ab])) (NotInfinite.Infinitesimal hax)]
              simp [h_st_ab, h_st_xb]
            ·
              apply NotInfinitesimal.NeStdPart_0
              rw [show (1 : ℝ*) = (1 : ℝ) by rfl]
              rw [StdPartAdd.eq.AddStdPart.NotInfinite (NotInfinite.Infinitesimal hxyb)]
              simp [h_st_yb]
          apply InfinitesimalSub.EqStdPart.NotInfinite
          ·
            by_contra! h
            have h := EqStdPart_0 h
            simp [h_eq, h_st_ab, h_st_xb, h_st_yb] at h
          ·
            simp [h_eq, h_st_ab, h_st_xb, h_st_yb]
        ·
          exact NotInfinitesimalAdd.of.NotInfinitesimal.Infinitesimal.comm hb hy
    ·
      have h_st_ab := EqStdPart hab
      have h_st_xy := EqStdPart hxy
      have hb0 := Ne_0.NotInfinitesimal hb
      have hy0 := Ne_0.NotInfinitesimal hy
      if h : (b + y) → 0 then
        simp [h]
        have h_eq : a + x = a / b * b + x / y * y := by
          rw [EqMulDiv.of.Ne_0 hy0]
          rw [EqMulDiv.of.Ne_0 hb0]
        if h_y_infty : y → ∞ then
          if h_b_infty : b → ∞ then
            have h_by_finite : ¬(b / (b + y)) → ∞ := by
              grind
            have : NeZero (b + y) := ⟨by grind⟩
            have := InfiniteDiv.NotInfinitesimal.Infinitesimal hb h
            contradiction
          else
            have h_by_infty := Hyperreal.InfiniteAdd.Infinite.NotInfinite h_b_infty h_y_infty
            have := Hyperreal.NotInfinitesimal.Infinite h_by_infty
            contradiction
        else if h_b_infty : b → ∞ then
          have h_by_infty := Hyperreal.InfiniteAdd.Infinite.NotInfinite h_y_infty h_b_infty
          rw [Add.comm] at h_by_infty
          have := Hyperreal.NotInfinitesimal.Infinite h_by_infty
          contradiction
        else
          rw [h_eq]
          apply Infinitesimal.EqStdPart_0.NotInfinite
          ·
            rw [show a / b * b + x / y * y = a / b * (b + y) + (x / y - a / b) * y by grind]
            apply NotInfiniteAdd.NotInfinite.NotInfinite
            ·
              apply NotInfiniteMul.of.NotInfinite.NotInfinite
              ·
                apply NotInfinite.NeStdPart_0 (by grind)
              ·
                apply NotInfiniteAdd.NotInfinite.NotInfinite h_b_infty h_y_infty
            ·
              apply NotInfiniteMul.of.NotInfinite.NotInfinite _ h_y_infty
              apply NotInfiniteSub.NotInfinite.NotInfinite
              ·
                apply NotInfinite.NeStdPart_0 (by grind)
              ·
                apply NotInfinite.NeStdPart_0 (by grind)
          ·
            rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite]
            ·
              rw [StdPartMul.eq.MulStdPartS.NotInfinite.NotInfinite (NotInfinite.NeStdPart_0 (by grind)) h_b_infty]
              rw [StdPartMul.eq.MulStdPartS.NotInfinite.NotInfinite (NotInfinite.NeStdPart_0 (by grind)) h_y_infty]
              rw [h_st_ab, h_st_xy]
              simp
              rw [AddStdPartS.eq.StdPartAdd.NotInfinite.NotInfinite h_b_infty h_y_infty]
              apply EqSt_0.of.Infinitesimal h
            ·
              apply NotInfiniteMul.of.NotInfinite.NotInfinite _ h_b_infty
              apply NotInfinite.NeStdPart_0 (by grind)
            ·
              apply NotInfiniteMul.of.NotInfinite.NotInfinite _ h_y_infty
              apply NotInfinite.NeStdPart_0 (by grind)
      else
        simp [h]
        apply InfinitesimalSub.EqStdPart.NotInfinite
        ·
          if h_y_infty : y → ∞ then
            if h_b_infty : b → ∞ then
              have h_x_infty : x → ∞ := by
                apply Infinite.of.NeSt_0.Infinite _ h_y_infty
                grind
              have h_a_infty : a → ∞ := by
                apply Infinite.of.NeSt_0.Infinite _ h_b_infty
                grind
              have h_eq' : (a + x) / (b + y) = a / b * (b / (b + y)) + x / y * (y / (b + y)) := by
                repeat rw [Mul_Div.eq.DivMul]
                repeat rw [EqMulDiv.of.Ne_0 (by grind)]
                rw [AddDivS.eq.DivAdd]
              rw [h_eq']
              have h_by_finite : ¬(b / (b + y)) → ∞ := by
                grind
              have h_yb_finite : ¬(y / (b + y)) → ∞ := by
                grind
              apply NotInfiniteAdd.NotInfinite.NotInfinite
              ·
                apply NotInfiniteMul.of.NotInfinite.NotInfinite _ h_by_finite
                apply NotInfinite.NeStdPart_0 (by grind)
              ·
                apply NotInfiniteMul.of.NotInfinite.NotInfinite _ h_yb_finite
                apply NotInfinite.NeStdPart_0 (by grind)
            else
              have h_x_infty : x → ∞ := by
                apply Infinite.of.NeSt_0.Infinite _ h_y_infty
                grind
              have h_a_infty : ¬a → ∞ := by
                apply NotInfinite.of.NotInfinite.NeSt_0 h_b_infty
                rw [StDiv.eq.InvStInv]
                grind
              rw [show (a + x) / (b + y) = (a / y + x / y) / (1 + b / y) by grind]
              apply Infinitesimal.NotInfinite.InfiniteDiv
              ·
                rw [Add.comm]
                apply NotInfinitesimalAdd.of.NotInfinitesimal.Infinitesimal (by simp)
                apply InfinitesimalDiv.NotInfinite.Infinite h_b_infty h_y_infty
              ·
                rw [Add.comm]
                apply NotInfiniteAdd.NotInfinite.NotInfinite
                ·
                  apply NotInfinite.NeStdPart_0 (by grind)
                ·
                  apply Infinitesimal.NotInfinite.InfiniteDiv hy h_a_infty
          else if h_b_infty : b → ∞ then
            have h_x_infty : ¬x → ∞ := by
              apply NotInfinite.of.NotInfinite.NeSt_0 h_y_infty
              rw [StDiv.eq.InvStInv]
              grind
            have h_a_infty : a → ∞ := by
              apply Infinite.of.NeSt_0.Infinite _ h_b_infty
              grind
            rw [show (a + x) / (b + y) = (a / b + x / b) / (1 + y / b) by grind]
            apply Infinitesimal.NotInfinite.InfiniteDiv
            ·
              rw [Add.comm]
              apply NotInfinitesimalAdd.of.NotInfinitesimal.Infinitesimal (by simp)
              apply InfinitesimalDiv.NotInfinite.Infinite h_y_infty h_b_infty
            ·
              apply NotInfiniteAdd.NotInfinite.NotInfinite
              ·
                apply NotInfinite.NeStdPart_0 (by grind)
              ·
                apply Infinitesimal.NotInfinite.InfiniteDiv hb h_x_infty
          else
            apply Infinitesimal.NotInfinite.InfiniteDiv h
            apply NotInfiniteAdd.NotInfinite.NotInfinite
            ·
              apply NotInfinite.of.NotInfinite.NeSt_0 h_b_infty
              rw [StDiv.eq.InvStInv]
              grind
            ·
              apply NotInfinite.of.NotInfinite.NeSt_0 h_y_infty
              rw [StDiv.eq.InvStInv]
              grind
        ·
          have h_eq : (a + x) / (b + y) = (a / b * b + x / y * y) / (b + y) := by
            rw [EqMulDiv.of.Ne_0 hy0]
            rw [EqMulDiv.of.Ne_0 hb0]
          have h_eq' : (a + x) / (b + y) = a / b * (b / (b + y)) + x / y * (y / (b + y)) := by
            rw [h_eq]
            ring
          if h_y_infty : y → ∞ then
            rw [h_eq']
            if h_b_infty : b → ∞ then
              have h_by_finite : ¬(b / (b + y)) → ∞ := by
                grind
              have h_yb_finite : ¬(y / (b + y)) → ∞ := by
                grind
              rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite]
              ·
                rw [StdPartMul.eq.MulStdPartS.NotInfinite.NotInfinite (NotInfinite.NeStdPart_0 (by grind)) h_by_finite]
                rw [StdPartMul.eq.MulStdPartS.NotInfinite.NotInfinite (NotInfinite.NeStdPart_0 (by grind)) h_yb_finite]
                rw [h_st_ab, h_st_xy]
                simp
                rw [AddStdPartS.eq.StdPartAdd.NotInfinite.NotInfinite h_by_finite h_yb_finite]
                rw [AddDivS.eq.DivAdd]
                simp [Div.eq.One.of.Ne_0 (Ne_0.NotInfinitesimal h)]
              ·
                apply NotInfiniteMul.of.NotInfinite.NotInfinite _ h_by_finite
                apply NotInfinite.NeStdPart_0 (by grind)
              ·
                apply NotInfiniteMul.of.NotInfinite.NotInfinite _ h_yb_finite
                apply NotInfinite.NeStdPart_0 (by grind)
            else
              have h_by_finite : ¬(b / (b + y)) → ∞ := by
                apply NotInfinite.NotInfinite.InfiniteDiv _ h_b_infty
                apply InfiniteAdd.Infinite.NotInfinite h_b_infty h_y_infty
              have h_yb_finite : ¬(y / (b + y)) → ∞ := by
                rw [Div.eq.DivDivS.of.Ne_0 (Ne_0.NotInfinitesimal hy)]
                rw [DivAdd.eq.AddDivS]
                rw [Div.eq.One.of.Ne_0 (by grind)]
                apply NotInfinite.NeStdPart_0
                rw [Div1.eq.Inv]
                rw [StInv.eq.InvSt]
                apply NeInv_0.of.Ne_0
                rw [show (1 : ℝ*) = (1 : ℝ) by rfl]
                rw [StdPartAdd.eq.AddStdPart.NotInfinite (NotInfinite.NotInfinite.InfiniteDiv h_y_infty h_b_infty)]
                simp [EqSt_0.of.NotInfinite.Infinite h_b_infty h_y_infty]
              rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite]
              ·
                rw [StdPartMul.eq.MulStdPartS.NotInfinite.NotInfinite (NotInfinite.NeStdPart_0 (by grind)) h_by_finite]
                rw [StdPartMul.eq.MulStdPartS.NotInfinite.NotInfinite (NotInfinite.NeStdPart_0 (by grind)) h_yb_finite]
                rw [h_st_ab, h_st_xy]
                simp
                rw [AddStdPartS.eq.StdPartAdd.NotInfinite.NotInfinite h_by_finite h_yb_finite]
                rw [AddDivS.eq.DivAdd]
                simp [Div.eq.One.of.Ne_0 (Ne_0.NotInfinitesimal h)]
              ·
                apply NotInfiniteMul.of.NotInfinite.NotInfinite _ h_by_finite
                apply NotInfinite.NeStdPart_0 (by grind)
              ·
                apply NotInfiniteMul.of.NotInfinite.NotInfinite _ h_yb_finite
                apply NotInfinite.NeStdPart_0 (by grind)
          else if h_b_infty : b → ∞ then
            rw [h_eq']
            have h_by_finite : ¬(b / (b + y)) → ∞ := by
              rw [Div.eq.DivDivS.of.Ne_0 (Ne_0.NotInfinitesimal hb)]
              rw [DivAdd.eq.AddDivS]
              rw [Div.eq.One.of.Ne_0 (by grind)]
              apply NotInfinite.NeStdPart_0
              rw [Div1.eq.Inv]
              rw [StInv.eq.InvSt]
              apply NeInv_0.of.Ne_0
              rw [show (1 : ℝ*) = (1 : ℝ) by rfl]
              rw [StdPartAdd.eq.Add_StdPart.NotInfinite _ (NotInfinite.NotInfinite.InfiniteDiv h_b_infty h_y_infty)]
              simp [EqSt_0.of.NotInfinite.Infinite h_y_infty h_b_infty]
            have h_yb_finite : ¬(y / (b + y)) → ∞ := by
              apply NotInfinite.NotInfinite.InfiniteDiv _ h_y_infty
              rw [Add.comm]
              apply InfiniteAdd.Infinite.NotInfinite h_y_infty h_b_infty
            rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite]
            ·
              rw [StdPartMul.eq.MulStdPartS.NotInfinite.NotInfinite (NotInfinite.NeStdPart_0 (by grind)) h_by_finite]
              rw [StdPartMul.eq.MulStdPartS.NotInfinite.NotInfinite (NotInfinite.NeStdPart_0 (by grind)) h_yb_finite]
              rw [h_st_ab, h_st_xy]
              simp
              rw [AddStdPartS.eq.StdPartAdd.NotInfinite.NotInfinite h_by_finite h_yb_finite]
              rw [AddDivS.eq.DivAdd]
              simp [Div.eq.One.of.Ne_0 (Ne_0.NotInfinitesimal h)]
            ·
              apply NotInfiniteMul.of.NotInfinite.NotInfinite _ h_by_finite
              apply NotInfinite.NeStdPart_0 (by grind)
            ·
              apply NotInfiniteMul.of.NotInfinite.NotInfinite _ h_yb_finite
              apply NotInfinite.NeStdPart_0 (by grind)
          else
            rw [h_eq]
            have h_a_finite : ¬(a / b * b) → ∞ := by
              rw [EqMulDiv.of.Ne_0 (Ne_0.NotInfinitesimal hb)]
              apply NotImp_Infty.of.NotImp_Infty h₀ h_b_infty
            have h_x_finite : ¬(x / y * y) → ∞ := by
              rw [EqMulDiv.of.Ne_0 (Ne_0.NotInfinitesimal hy)]
              apply NotImp_Infty.of.NotImp_Infty h₁ h_y_infty
            rw [StdPartDiv.eq.DivStdPartS.NotInfinitesimal.NotInfinite _ h]
            ·
              apply EqDiv.of.Eq_Mul.Ne_0
              ·
                apply NeSt_0.of.NotInfinite.NotInfinitesimal
                have := NotInfiniteAdd.NotInfinite.NotInfinite h_b_infty h_y_infty
                grind
              ·
                simp
                rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite h_a_finite h_x_finite]
                rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite h_b_infty h_y_infty]
                repeat rw [StdPartMul.eq.MulStdPartS.NotInfinite.NotInfinite (NotInfinite.NeStdPart_0 (by grind)) (by assumption)]
                simp [h_st_ab, h_st_xy]
            ·
              apply NotInfiniteAdd.NotInfinite.NotInfinite h_a_finite h_x_finite


-- created on 2026-07-25
-- updated on 2027-01-01
