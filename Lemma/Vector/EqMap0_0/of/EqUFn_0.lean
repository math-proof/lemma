import Lemma.Vector.Zero.eq.Replicate


@[path]
private lemma main
  [Zero γ] [Zero δ]
-- given
  (f : γ → δ) (hf : f 0 = 0) :
-- imply
  (0 : List.Vector γ n).map f = 0 := by
-- proof
  have hmap : (0 : List.Vector γ n).map f = List.Vector.replicate n (f 0) := by
    rw [Vector.Zero.eq.Replicate]
    apply Subtype.ext
    simp [List.Vector.map, List.Vector.replicate, List.map_replicate]
  rw [hmap, hf, ← Vector.Zero.eq.Replicate]

@[path]
private lemma Fun
  [Zero γ] [Zero δ]
  {f : γ → δ}
-- given
  (hf : f 0 = 0) :
-- imply
  (0 : Fin n → γ).map f = 0 := by
-- proof
  ext i
  exact hf


-- created on 2026-09-15
-- updated on 2026-11-29
