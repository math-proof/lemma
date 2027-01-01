import Initialize.Tactic.Attr.Basic


/--
[height_bound_from_dim_bounds](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/SyzygiesKoszul.lean)
-/
@[path]
private lemma main
  {h₀ : WithBot ENat}
  {n h₁ : ℕ}
-- given
  (h₂ : ENat)
  (h_le : h₀ + h₂ ≤ (n : WithBot ENat))
  (h_ge : (n : WithBot ENat) ≤ h₀ + h₂)
  (h_dim : h₀ + (h₁ : WithBot ENat) ≤ (n : WithBot ENat)) :
-- imply
  (h₁ : ENat) ≤ h₂ := by
-- proof
  have h_eq : h₀ + (h₂ : WithBot ENat) = (n : WithBot ENat) := le_antisymm h_le h_ge
  if hdim : h₀ = ⊥ then
    rw [hdim, WithBot.bot_add] at h_eq
    exact absurd h_eq.symm WithBot.coe_ne_bot
  else
    obtain ⟨dim_val, rfl⟩ := WithBot.ne_bot_iff_exists.mp hdim
    if hht : h₂ = ⊤ then
      subst hht
      exact le_top
    else
      if hdv : dim_val = ⊤ then
        exfalso
        rw [hdv, ← WithBot.coe_add, top_add] at h_eq
        exact absurd (WithBot.coe_injective h_eq) (ENat.top_ne_natCast n)
      else
        obtain ⟨h_nat, rfl⟩ := WithTop.ne_top_iff_exists.mp hht
        obtain ⟨d_nat, rfl⟩ := WithTop.ne_top_iff_exists.mp hdv
        have h1 : (d_nat : ENat) + (h_nat : ENat) = (n : ENat) := by
          apply WithBot.coe_injective
          rwa [WithBot.coe_add]
        have h2 : (d_nat : ENat) + (h₁ : ENat) ≤ (n : ENat) := by
          apply WithBot.coe_le_coe.mp
          rwa [WithBot.coe_add]
        have h1n : d_nat + h_nat = n := by
          exact_mod_cast h1
        have h2n : d_nat + h₁ ≤ n := by
          exact_mod_cast h2
        exact ENat.natCast_le_natCast.mpr (show h₁ ≤ h_nat by omega)


-- created on 2026-10-24
-- updated on 2027-01-01
