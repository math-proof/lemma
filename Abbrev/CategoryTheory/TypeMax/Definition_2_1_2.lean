module
public import Class.CategoryTheory.LeftModuleCategory.Type.Category.MonoidalCategory.Type.Category
@[expose] public section


namespace CategoryTheory

/-- Alias for `LeftModuleCategory` matching the textbook numbering in EGNO. -/
abbrev Definition_2_1_2 := @LeftModuleCategory

attribute [reassoc] LeftModuleCategory.actTensorHom_def
attribute [reassoc, simp] LeftModuleCategory.actWhiskerLeft_id
attribute [reassoc, simp] LeftModuleCategory.actId_whiskerRight
attribute [reassoc (attr := simp)] LeftModuleCategory.actTensorHom_comp
attribute [reassoc] LeftModuleCategory.actAssociator_naturality
attribute [reassoc] LeftModuleCategory.actLeftUnitor_naturality
attribute [reassoc (attr := simp)] LeftModuleCategory.actPentagon
attribute [reassoc (attr := simp)] LeftModuleCategory.actTriangle

end CategoryTheory
