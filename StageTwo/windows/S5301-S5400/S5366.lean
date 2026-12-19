import Direct300.Schedule

namespace Direct300.S5366

def slice : Slice := ⟨18850411785, 18853764413, 62468606846, 62480250795, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209540 := by decide +kernel

def plan : Schedule 18850411785 18853764413 62468606846 62480250795 :=
  .leaf slice bounds.1

end Direct300.S5366
