import Direct300.Schedule

namespace Direct300.S6592

def slice : Slice := ⟨22941734794, 22945057516, 76744088818, 76755732767, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207671 := by decide +kernel

def plan : Schedule 22941734794 22945057516 76744088818 76755732767 :=
  .leaf slice bounds.1

end Direct300.S6592
