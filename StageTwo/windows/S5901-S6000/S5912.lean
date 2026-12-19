import Direct300.Schedule

namespace Direct300.S5912

def slice : Slice := ⟨20677023633, 20680362113, 68826203219, 68837847170, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208655 := by decide +kernel

def plan : Schedule 20677023633 20680362113 68826203219 68837847170 :=
  .leaf slice bounds.1

end Direct300.S5912
