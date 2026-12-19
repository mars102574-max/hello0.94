import Direct300.Schedule

namespace Direct300.S8896

def slice : Slice := ⟨30545528685, 30548808765, 103571748250, 103583392196, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205005 := by decide +kernel

def plan : Schedule 30545528685 30548808765 103571748250 103583392196 :=
  .leaf slice bounds.1

end Direct300.S8896
