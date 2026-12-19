import Direct300.Schedule

namespace Direct300.S5687

def slice : Slice := ⟨19925231543, 19928575674, 66206314604, 66217958553, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209009 := by decide +kernel

def plan : Schedule 19925231543 19928575674 66206314604 66217958553 :=
  .leaf slice bounds.1

end Direct300.S5687
