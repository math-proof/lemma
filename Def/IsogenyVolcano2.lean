module
public import Initialize.Tactic.Attr.Basic
public import Structure.IsogenyVolcano.Prime.Type.Fintype.DecidableEq.Multigraph.Nat.Function_FinAddDepth1.SurjectiveLevel.Nat.LeSurfaceDegree2.All_ImpEqS.All_ImpGtLevel_0EqDegreeOnGraph_Fun_EqAdd_1.All_Imp_OrAndEqSLevel_0OrEqSAdd_1.All_ImpLtLevel_DepthEqDegreeGraph_Add_1.IsConnected
public import Def.MultigraphBool
public import Def.Fin2.Bool
@[expose] public section


def depthOneVolcano : IsogenyVolcano 2 where
  prime := by decide
  V := Bool
  instFintype := inferInstance
  instDecEq := inferInstance
  graph := depthOneGraph
  depth := 1
  level := depthOneLevel
  level_surj := by
    intro i
    fin_cases i
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  surfaceDegree := 2
  surfaceDegree_le := by decide
  surface_regular := by
    intro v hv
    cases v with
    | false => decide
    | true => exact absurd hv (by decide)
  unique_parent := by
    intro v hv
    cases v with
    | false => exact absurd hv (by decide)
    | true => decide
  edges_between_levels := by
    intro v w h
    cases v <;> cases w <;>
      simp [depthOneLevel, depthOneGraph] at h ⊢
  degree_eq := by
    intro v hv
    cases v <;>
      simp [depthOneLevel, Multigraph.degree, depthOneGraph] at hv ⊢
  connected := by
    intro v w
    cases v <;> cases w
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [Multigraph.Adj, depthOneGraph])
    · exact Relation.ReflTransGen.single (by simp [Multigraph.Adj, depthOneGraph])
    · exact Relation.ReflTransGen.refl
