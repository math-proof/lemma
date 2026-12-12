module
public import Initialize.Tactic.Attr.Basic


/--
[Ideal.generators_iff_cotangent_span](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/GeneratorsModM2.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [IsLocalRing R]
  [IsNoetherianRing R]
  {s : Set (IsLocalRing.maximalIdeal R)} :
-- imply
  Ideal.span (Subtype.val '' s) = IsLocalRing.maximalIdeal R ↔ Submodule.span (IsLocalRing.ResidueField R) ((IsLocalRing.maximalIdeal R).toCotangent '' s) = ⊤ := by
-- proof
  rw [← Ideal.submodule_span_eq, Submodule.span_val_image_eq_iff,
    IsLocalRing.CotangentSpace.span_image_eq_top_iff]

/--
[Ideal.generators_iff_cotangent_span_fin](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/GeneratorsModM2.lean)
-/
@[path]
private lemma generators_iff_cotangent_span_fin
  [CommRing R]
  [IsLocalRing R]
  [IsNoetherianRing R]
  {n : ℕ}
  {t : Fin n → IsLocalRing.maximalIdeal R} :
-- imply
  Ideal.span (Set.range (Subtype.val ∘ t)) = IsLocalRing.maximalIdeal R ↔ Submodule.span (IsLocalRing.ResidueField R) (Set.range ((IsLocalRing.maximalIdeal R).toCotangent ∘ t)) = ⊤ := by
-- proof
  rw [Set.range_comp Subtype.val t,
    Set.range_comp (IsLocalRing.maximalIdeal R).toCotangent t]
  exact main (s := Set.range t)


-- created on 2026-10-23
-- updated on 2026-12-12
