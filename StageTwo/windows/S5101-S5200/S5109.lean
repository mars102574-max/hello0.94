import Direct300.Schedule

namespace Direct300.S5109

def slice : Slice := ⟨17987864419, 17991224257, 59476111850, 59487755796, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 209990 := by decide +kernel

def plan : Schedule 17987864419 17991224257 59476111850 59487755796 :=
  .leaf slice bounds.1

end Direct300.S5109
