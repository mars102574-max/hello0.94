import Direct300.Schedule

namespace Direct300.S9163

def slice : Slice := ⟨31420755515, 31424031447, 106680682737, 106692326688, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204746 := by decide +kernel

def plan : Schedule 31420755515 31424031447 106680682737 106692326688 :=
  .leaf slice bounds.1

end Direct300.S9163
