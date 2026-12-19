import Direct300.Schedule

namespace Direct300.S8234

def slice : Slice := ⟨28370552781, 28373843760, 95863453743, 95875097692, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205687 := by decide +kernel

def plan : Schedule 28370552781 28373843760 95863453743 95875097692 :=
  .leaf slice bounds.1

end Direct300.S8234
