import Direct300.Schedule

namespace Direct300.S5083

def slice : Slice := ⟨17900498477, 17903859067, 59173369163, 59185013113, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210037 := by decide +kernel

def plan : Schedule 17900498477 17903859067 59173369163 59185013113 :=
  .leaf slice bounds.1

end Direct300.S5083
