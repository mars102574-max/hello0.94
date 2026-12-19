import Direct300.Schedule

namespace Direct300.S0486

def slice : Slice := ⟨1915670993, 1919411994, 5651247743, 5662879712, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 233813 := by decide +kernel

def plan : Schedule 1915670993 1919411994 5651247743 5662879712 :=
  .leaf slice bounds.1

end Direct300.S0486
