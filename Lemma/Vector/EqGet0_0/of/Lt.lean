import Lemma.Vector.EqGet0_0
open Vector


/--
attribute generated:
- [path](?lemma=Vector.EqGet0_0.of.Lt)
- [subst 0](?lemma=Vector.EqGet0_0.of.Lt.Eq_0)
-/
@[path, subst 0]
private lemma main
  [Zero α]
-- given
  (h_i : i < n) :
-- imply
  (0 : List.Vector α n)[i] = 0 :=
-- proof
  EqGet0_0 ⟨i, h_i⟩

@[path, subst 0]
private lemma Fun
  [Zero α]
-- given
  (h_i : i < n) :
-- imply
  (0 : Fin n → α)[i] = 0 :=
-- proof
  EqGet0_0.fun ⟨i, h_i⟩


-- created on 2025-09-04
-- updated on 2026-12-02
