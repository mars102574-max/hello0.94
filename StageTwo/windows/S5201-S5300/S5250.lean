import Direct300.Schedule

namespace Direct300.S5250

def slice : Slice := ⟨18461320045, 18464675880, 61117908715, 61129552663, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209740 := by decide +kernel

def plan : Schedule 18461320045 18464675880 61117908715 61129552663 :=
  .leaf slice bounds.1

end Direct300.S5250
