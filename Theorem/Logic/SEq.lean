module

public import Mathlib.Tactic
public import Notation.Logic.SEq

public section

@[symm]
public theorem SEq.symm
  {α : Sort u} {Vector : α → Sort v} {n m : α} {a : Vector n} {b : Vector m}
  (h : SEq a b) :
  SEq b a :=
  ⟨h.1.symm, h.2.symm⟩

public theorem SEq.comm
  {α : Sort u} {Vector : α → Sort v} {n m : α} {a : Vector n} {b : Vector m} :
  a ≃ b ↔ b ≃ a :=
  Iff.intro SEq.symm SEq.symm

public theorem SEq.trans
  (h₀ : SEq a b)
  (h₁ : SEq b c) :
  SEq a c :=
  ⟨h₀.1.trans h₁.1, h₀.2.trans h₁.2⟩

@[refl]
public theorem SEq.rfl
  {α : Sort u} {Vector : α → Sort v} {n : α}
  (a : Vector n) :
  a ≃ a :=
  ⟨by rfl, HEq.rfl⟩

public theorem SEq.cast.comm
  {α : Sort u} {Vector : α → Sort v} {n m : α} {a : Vector n} {b : Vector m}
  (h : SEq a b) :
  a = cast (congrArg Vector h.left.symm) b :=
  match h with
  | ⟨Eq.refl _, h⟩ => h.eq

public theorem SEq.cast
  {α : Sort u} {Vector : α → Sort v} {n m : α} {a : Vector n} {b : Vector m}
  (h : SEq a b) :
  cast (congrArg Vector h.left) a = b :=
  match h with
  | ⟨Eq.refl _, h⟩ => h.eq

public theorem Not.SEq.symm
  {α : Sort u} {Vector : α → Sort v} {n m : α} {a : Vector n} {b : Vector m}
  (h : ¬SEq a b) :
  ¬SEq b a :=
  fun h' => h h'.symm

public theorem Not.HEq.symm
  {α β : Sort u} {a : α} {b : β}
  (h : ¬a ≍ b) :
  ¬b ≍ a :=
  fun h' => h h'.symm