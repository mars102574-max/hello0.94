import Direct300.Schedule

namespace Direct300.S4506

def slice : Slice := ⟨15956394560, 15959772990, 52454810357, 52466454307, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211152 := by decide +kernel

def plan : Schedule 15956394560 15959772990 52454810357 52466454307 :=
  .leaf slice bounds.1

end Direct300.S4506
