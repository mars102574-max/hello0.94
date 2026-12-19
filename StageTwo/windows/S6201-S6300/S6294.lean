import Direct300.Schedule

namespace Direct300.S6294

def slice : Slice := ⟨21950573568, 21953902968, 73274191895, 73285835845, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208088 := by decide +kernel

def plan : Schedule 21950573568 21953902968 73274191895 73285835845 :=
  .leaf slice bounds.1

end Direct300.S6294
