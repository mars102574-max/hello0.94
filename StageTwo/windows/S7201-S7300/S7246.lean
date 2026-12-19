import Direct300.Schedule

namespace Direct300.S7246

def slice : Slice := ⟨25110287656, 25113596805, 84359231730, 84370875679, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206822 := by decide +kernel

def plan : Schedule 25110287656 25113596805 84359231730 84370875679 :=
  .leaf slice bounds.1

end Direct300.S7246
