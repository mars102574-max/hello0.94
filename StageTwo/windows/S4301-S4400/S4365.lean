import Direct300.Schedule

namespace Direct300.S4365

def slice : Slice := ⟨15479699660, 15483083135, 50813007131, 50824652138, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211468 := by decide +kernel

def plan : Schedule 15479699660 15483083135 50813007131 50824652138 :=
  .leaf slice bounds.1

end Direct300.S4365
