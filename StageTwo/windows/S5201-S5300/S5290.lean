import Direct300.Schedule

namespace Direct300.S5290

def slice : Slice := ⟨18595531690, 18598886411, 61583666691, 61595310641, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209671 := by decide +kernel

def plan : Schedule 18595531690 18598886411 61583666691 61595310641 :=
  .leaf slice bounds.1

end Direct300.S5290
