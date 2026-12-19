import Direct300.Schedule

namespace Direct300.S6556

def slice : Slice := ⟨22822102206, 22825425717, 76324906638, 76336550587, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207720 := by decide +kernel

def plan : Schedule 22822102206 22825425717 76324906638 76336550587 :=
  .leaf slice bounds.1

end Direct300.S6556
