module
public import Def.FC.OeisA22030_conjecture
@[expose] public section


namespace OeisA22030

def err (n : ℕ) : ℤ :=
  if n < 2 then 0 else (b (n - 1) : ℤ) ^ 2 - b (n - 2) * b n

def e (k : ℕ) : ℤ := (-1 : ℤ) ^ k * err (k + 2)

end OeisA22030
