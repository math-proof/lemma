import Lemma.Vector.Eq.is.All_EqGetS
import Lemma.Vector.GetMap.eq.UFnGet
import Lemma.Vector.GetRepeat.eq.Get_Mod.of.Lt_Mul
open Vector


/--
attribute generated:
- [path](?lemma=Vector.RepeatMap.eq.MapRepeat)
- [comm](?lemma=Vector.RepeatMap.eq.MapRepeat)
-/
@[path, comm]
private lemma main
  {β : Type*}
-- given
  (v : List.Vector α n)
  (f : α → β)
  (d : ℕ) :
-- imply
  (v.map f).repeat d = (v.repeat d).map f := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro i
  erw [GetMap.eq.UFnGet.fin (i := i)]
  erw [GetRepeat.eq.Get_Mod.of.Lt_Mul.fin]
  erw [GetRepeat.eq.Get_Mod.of.Lt_Mul.fin]
  erw [GetMap.eq.UFnGet.fin]

/-- The function view of `RepeatMap`: mapping commutes with repeating. -/
@[path, comm]
private lemma Fun
-- given
  (v : Fin n → α)
  (f : α → β)
  (d : ℕ) :
-- imply
  Function.repeat (Function.map v f) d = Function.map (Function.repeat v d) f := by
-- proof
  funext i
  simp [Function.repeat, Function.map, Function.replicate, Function.flatten]


-- created on 2026-08-12
-- updated on 2026-11-30
