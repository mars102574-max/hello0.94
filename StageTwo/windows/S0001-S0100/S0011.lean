import Direct300.Schedule

namespace Direct300.S0011

def slice : Slice := ⟨50000000, 54611690, 118488123, 130183559, 11695436⟩

theorem bounds : slice.Valid ∧ slice.pages = 288231 := by decide +kernel

def plan : Schedule 50000000 54611690 118488123 130183559 :=
  .leaf slice bounds.1

end Direct300.S0011
