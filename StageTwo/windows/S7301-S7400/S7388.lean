import Direct300.Schedule

namespace Direct300.S7388

def slice : Slice := ⟨25579990755, 25583297133, 86012672543, 86024316494, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206649 := by decide +kernel

def plan : Schedule 25579990755 25583297133 86012672543 86024316494 :=
  .leaf slice bounds.1

end Direct300.S7388
