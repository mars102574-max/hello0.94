import Direct300.Schedule

namespace Direct300.S5569

def slice : Slice := ⟨19530442600, 19533789792, 64832328575, 64843972523, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209200 := by decide +kernel

def plan : Schedule 19530442600 19533789792 64832328575 64843972523 :=
  .leaf slice bounds.1

end Direct300.S5569
