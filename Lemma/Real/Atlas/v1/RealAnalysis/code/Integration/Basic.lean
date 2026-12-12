module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.RealAnalysis.code.Integration.Basic.Part2
open Integration Set Filter Topology


public abbrev Integration.Partition.n_pos_of_lt
  {a b : ℝ}
  {P : Partition a b}
-- given
  (hab : a < b) :
-- imply
  P.n > 0 := by
-- proof
  by_contra h
  have hn : P.n = 0 := by omega
  have hlast : Fin.last P.n = (0 : Fin (P.n + 1)) := by ext; simp [hn]
  have := P.last; rw [hlast] at this
  linarith [P.first, hab]

public abbrev Integration.Partition.mesh_pos_of_lt
  {a b : ℝ}
  {P : Partition a b}
-- given
  (hab : a < b) :
-- imply
  P.mesh > 0 := by
-- proof
  have hn : P.n ≠ 0 := (Integration.Partition.n_pos_of_lt hab).ne'
  have i₀ : Fin P.n := ⟨0, Nat.pos_of_ne_zero hn⟩
  unfold Partition.mesh
  rw [dite_eq_right hn]
  have hlt : P.points i₀.castSucc < P.points i₀.succ :=
    P.ordered Fin.castSucc_lt_succ
  calc
    _ < P.points i₀.succ - P.points i₀.castSucc := sub_pos.mpr hlt
    _ ≤ Finset.sup' Finset.univ _
      (fun i : Fin P.n => P.points i.succ - P.points i.castSucc) :=
      Finset.le_sup' (fun i : Fin P.n => P.points i.succ - P.points i.castSucc)
        (Finset.mem_univ i₀)

public abbrev Integration.riemannSum_eq_zero_of_n_eq_zero
  {a b : ℝ}
  {f : ℝ → ℝ}
  {T : TaggedPartition a b}
-- given
  (h : T.n = 0) :
-- imply
  riemannSum f T = 0 := by
-- proof
  unfold riemannSum
  have : IsEmpty (Fin T.n) := by rw [h]; infer_instance
  exact Fintype.sum_empty _

/--
[Partition.n_pos_of_lt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/Basic.lean)
-/
@[path]
private lemma main
  {a b : ℝ}
  {P : Partition a b}
-- given
  (hab : a < b) :
-- imply
  P.n > 0 :=
-- proof
  Integration.Partition.n_pos_of_lt hab

/--
[Partition.mesh_pos_of_lt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/Basic.lean)
-/
@[path]
private lemma mesh_pos_of_lt
  {a b : ℝ}
  {P : Partition a b}
-- given
  (hab : a < b) :
-- imply
  P.mesh > 0 :=
-- proof
  Integration.Partition.mesh_pos_of_lt hab

/--
[riemannSum_eq_zero_of_n_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/Basic.lean)
-/
@[path]
private lemma riemannSum_eq_zero_of_n_eq_zero
  {a b : ℝ}
  {f : ℝ → ℝ}
  {T : TaggedPartition a b}
-- given
  (h : T.n = 0) :
-- imply
  riemannSum f T = 0 :=
-- proof
  Integration.riemannSum_eq_zero_of_n_eq_zero h


-- created on 2026-10-23
-- updated on 2026-12-12
