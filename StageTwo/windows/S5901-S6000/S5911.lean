import Direct300.Schedule

namespace Direct300.S5911

def slice : Slice := ⟨20673685129, 20677023633, 68814559272, 68826203219, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208657 := by decide +kernel

def plan : Schedule 20673685129 20677023633 68814559272 68826203219 :=
  .leaf slice bounds.1

end Direct300.S5911
