import Lemma.Hyperreal.Infinite.Infinite.StDiv.ne.Zero
import Lemma.Hyperreal.Infinitesimal.Infinitesimal.StDiv.ne.Zero
import Lemma.Hyperreal.InfiniteMul.Infinite.Infinite
import Lemma.Hyperreal.StdPartInv.eq.Inv.EqStdPart
import Lemma.Hyperreal.Lt0StdPartInvMul.Lt0StdPartDiv.NotInfinite.NotInfinite.NotInfinitesimal.NotInfinitesimal
open Hyperreal ArchimedeanClass


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h_st : stdPart (a / b) = 1)
  (h_a : ¬a → 0) :
-- imply
  0 ≤ stdPart (a * b)⁻¹ := by
-- proof
  if h_a_inf : a → ∞ then
    have h_b_inf := Infinite.Infinite.StDiv.ne.Zero.left (h_st.trans_ne one_ne_zero) h_a_inf
    have h_ab_inf := InfiniteMul.Infinite.Infinite h_a_inf h_b_inf
    have h_nonneg_st_inv_ab := EqStdPart_0 h_ab_inf
    have h_nonneg_st_inv_ab := StdPartInv.eq.Inv.EqStdPart h_nonneg_st_inv_ab
    conv_rhs at h_nonneg_st_inv_ab => simp
    linarith
  else
    have h_b := NotInfinitesimal.NotInfinitesimal.StDiv.ne.Zero (by linarith) h_a (b := b)
    have h_b_inf := NotInfinite.NotInfinite.StDiv.ne.Zero (by linarith) h_a_inf (b := b)
    linarith [Lt0StdPartInvMul.Lt0StdPartDiv.NotInfinite.NotInfinite.NotInfinitesimal.NotInfinitesimal h_a h_b h_a_inf h_b_inf (by linarith)]


-- created on 2025-12-18
-- updated on 2026-12-31
