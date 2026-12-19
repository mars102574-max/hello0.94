import Direct300.Schedule

namespace Direct300.S1425

def slice : Slice := ⟨5325440494, 5328999546, 16576679409, 16588324421, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 222441 := by decide +kernel

def plan : Schedule 5325440494 5328999546 16576679409 16588324421 :=
  .leaf slice bounds.1

end Direct300.S1425
