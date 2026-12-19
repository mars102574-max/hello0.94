import Direct300.Schedule

namespace Direct300.S5043

def slice : Slice := ⟨17766051044, 17769412798, 58707611189, 58719255138, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210110 := by decide +kernel

def plan : Schedule 17766051044 17769412798 58707611189 58719255138 :=
  .leaf slice bounds.1

end Direct300.S5043
