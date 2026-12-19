import Direct300.Schedule

namespace Direct300.S6240

def slice : Slice := ⟨21770751742, 21774082388, 72645418627, 72657062575, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208166 := by decide +kernel

def plan : Schedule 21770751742 21774082388 72645418627 72657062575 :=
  .leaf slice bounds.1

end Direct300.S6240
