import Direct300.Schedule

namespace Direct300.S6593

def slice : Slice := ⟨22945057516, 22948380216, 76755732767, 76767376714, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207669 := by decide +kernel

def plan : Schedule 22945057516 22948380216 76755732767 76767376714 :=
  .leaf slice bounds.1

end Direct300.S6593
