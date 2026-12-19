import Direct300.Schedule

namespace Direct300.S5588

def slice : Slice := ⟨19594034778, 19597381473, 65053563615, 65065207564, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209169 := by decide +kernel

def plan : Schedule 19594034778 19597381473 65053563615 65065207564 :=
  .leaf slice bounds.1

end Direct300.S5588
