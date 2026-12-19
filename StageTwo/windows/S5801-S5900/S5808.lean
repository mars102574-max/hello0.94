import Direct300.Schedule

namespace Direct300.S5808

def slice : Slice := ⟨20329686576, 20333027638, 67615232484, 67626876432, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208817 := by decide +kernel

def plan : Schedule 20329686576 20333027638 67615232484 67626876432 :=
  .leaf slice bounds.1

end Direct300.S5808
