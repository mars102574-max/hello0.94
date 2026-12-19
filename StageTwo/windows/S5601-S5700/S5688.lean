import Direct300.Schedule

namespace Direct300.S5688

def slice : Slice := ⟨19928575674, 19931919780, 66217958553, 66229602504, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209007 := by decide +kernel

def plan : Schedule 19928575674 19931919780 66217958553 66229602504 :=
  .leaf slice bounds.1

end Direct300.S5688
