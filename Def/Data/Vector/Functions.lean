module
public import Def.Data.Vector.Basic.Part2
public import Instance.Data.Vector.Basic.Arithmetic
public import Class.Analysis.SpecialFunctions.Exponential
public import Class.Analysis.SpecialFunctions.Trigonometric
@[expose] public section


namespace List.Vector

/--
Elementwise sine. Available for `Vector ℝ n` and `Vector ℂ n` via `Sin`.
-/
def sin [Sin α] (x : Vector α n) : Vector α n :=
  x.map Sin.sin

/--
Elementwise cosine. Available for `Vector ℝ n` and `Vector ℂ n` via `Cos`.
-/
def cos [Cos α] (x : Vector α n) : Vector α n :=
  x.map Cos.cos

/--
Elementwise cotangent. Available for `Vector ℝ n` and `Vector ℂ n` via `Cot`.
-/
def cot [Cot α] (x : Vector α n) : Vector α n :=
  x.map Cot.cot

/--
Elementwise tangent. Available for `Vector ℝ n` and `Vector ℂ n` via `Tan`.
-/
def tan [Tan α] (x : Vector α n) : Vector α n :=
  x.map Tan.tan

def softmax [Exp α] (x : Vector α n) : Vector α n :=
  let x_exp := x.map Exp.exp
  x_exp / x_exp.sum

def sigmoid [Exp α] (x : Vector α n) : Vector α n :=
  1 / (1 + (-x).map Exp.exp)

def argminmax [NeZero n] (x : Vector α n) (cmp : α → α → Prop) [DecidableRel cmp] : Fin n :=
  Nat.rec
    (motive := fun n => (n ≠ 0) → Vector α n → Fin n)
    (fun h_n _ => False.elim (h_n rfl))
    (fun n ih _ v =>
      if h_n : n = 0 then
        0
      else
        let i := ih h_n v.tail
        if cmp v.head (v.tail.get i) then
          i.succ
        else
          0
    )
    n (NeZero.ne n) x

def argmin [NeZero n] [LT α] [DecidableLT α] (x : Vector α n) : Fin n := x.argminmax GT.gt

def argmax [NeZero n] [LT α] [DecidableLT α] (x : Vector α n) : Fin n := x.argminmax LT.lt

/--
def v : List.Vector Float 5 := ⟨[3, 1, 4, 1, 5], by simp⟩
#eval v.min  -- Output: 1
-/
def min [NeZero n] [LT α] [DecidableLT α] (x : Vector α n) : α := x.get x.argmin

/--
```lean
def v : List.Vector Float 4 := ⟨[2.5, 3.6, 1.2, 4.8], by simp⟩
#eval v.max  -- Output: 4.8
```
-/
def max [NeZero n] [LT α] [DecidableLT α] (x : Vector α n) : α := x.get x.argmax

/--
array minimum / maximum of each row column in a matrix, similar to `Tensor.aminmax` in PyTorch
-/
def aminmax [NeZero m] (x : Vector (Vector α n) m) (cmp : α → α → Prop) [DecidableRel cmp] : Vector α n :=
  x.transpose.map (fun v => v.get (v.argminmax cmp))

/--
Returns the array index of the minimum/maximum element for each column.
-/
def argAminmax [NeZero m] (x : Vector (Vector α n) m) (cmp : α → α → Prop) [DecidableRel cmp] : Vector (Fin m) n :=
  x.transpose.map (fun v => v.argminmax cmp)

end List.Vector

/-- Elementwise sine on a finitely indexed function. -/
def Function.sin [Sin α] (x : Fin n → α) : Fin n → α :=
  fun j => Sin.sin (x j)

/-- Elementwise cosine on a finitely indexed function. -/
def Function.cos [Cos α] (x : Fin n → α) : Fin n → α :=
  fun j => Cos.cos (x j)

/-- Elementwise sigmoid on a finitely indexed function. -/
def Function.sigmoid [Exp α] (x : Fin n → α) : Fin n → α :=
  fun j => 1 / (1 + Exp.exp (-(x j)))

/-- The function view of `List.Vector.argminmax`. -/
def Function.argminmax [NeZero n] (x : Fin n → α) (cmp : α → α → Prop) [DecidableRel cmp] : Fin n :=
  Nat.rec
    (motive := fun n => (n ≠ 0) → (Fin n → α) → Fin n)
    (fun h_n _ => False.elim (h_n rfl))
    (fun n ih _ v =>
      if h_n : n = 0 then
        0
      else
        let tail : Fin n → α := fun i => v i.succ
        let i := ih h_n tail
        if cmp (Function.head v) (tail i) then
          i.succ
        else
          0
    )
    n (NeZero.ne n) x

/-- The function view of `List.Vector.aminmax`. -/
def Function.aminmax [NeZero m] (x : Fin m → Fin n → α) (cmp : α → α → Prop) [DecidableRel cmp] : Fin n → α :=
  fun j =>
    let v := Function.transpose x j
    v (Function.argminmax v cmp)

/-- The function view of `List.Vector.argAminmax`. -/
def Function.argAminmax [NeZero m] (x : Fin m → Fin n → α) (cmp : α → α → Prop) [DecidableRel cmp] : Fin n → Fin m :=
  fun j => Function.argminmax (Function.transpose x j) cmp
