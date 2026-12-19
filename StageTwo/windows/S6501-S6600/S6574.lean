import Direct300.Schedule

namespace Direct300.S6574

def slice : Slice := ⟨22881922051, 22885245167, 76534497726, 76546141675, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207695 := by decide +kernel

def plan : Schedule 22881922051 22885245167 76534497726 76546141675 :=
  .leaf slice bounds.1

end Direct300.S6574
