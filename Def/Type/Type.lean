module
@[expose] public section


/--
Scalar ReLU: `max x 0`.
[relu](https://pytorch.org/docs/stable/generated/torch.nn.functional.relu.html)
-/
def relu [Zero α] [Max α] (x : α) : α :=
  max x 0
