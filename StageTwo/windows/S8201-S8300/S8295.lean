import Direct300.Schedule

namespace Direct300.S8295

def slice : Slice := ⟨28571271162, 28574561097, 96573734657, 96585378604, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205621 := by decide +kernel

def plan : Schedule 28571271162 28574561097 96573734657 96585378604 :=
  .leaf slice bounds.1

end Direct300.S8295
