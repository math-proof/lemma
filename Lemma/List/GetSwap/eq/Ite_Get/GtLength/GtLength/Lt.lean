module
public import Lemma.List.GetSwap.eq.Ite_Get.GtLength.GtLength.GtLength
public import Lemma.Nat.Lt.of.Lt.Lt


@[path]
private lemma main
  {s : List α}
  {i j t : ℕ}
-- given
  (h₀ : i < j)
  (h₁ : s.length > j)
  (h₂ : s.length > t) :
-- imply
  (s.swap i j)[t]'(List.length_swap.symm ▸ h₂) =
    if t = i then
      s[j]'h₁
    else if t = j then
      s[i]'(Nat.Lt.of.Lt.Lt h₀ h₁)
    else
      s[t]'h₂ := by
-- proof
  exact List.GetSwap.eq.Ite_Get.GtLength.GtLength.GtLength (Nat.Lt.of.Lt.Lt h₀ h₁) h₁ h₂


-- created on 2025-06-07
-- updated on 2027-01-01
