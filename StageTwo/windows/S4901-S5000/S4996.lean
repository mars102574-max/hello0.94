import Direct300.Schedule

namespace Direct300.S4996

def slice : Slice := ⟨17608015517, 17611378652, 58160345565, 58171989515, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210196 := by decide +kernel

def plan : Schedule 17608015517 17611378652 58160345565 58171989515 :=
  .leaf slice bounds.1

end Direct300.S4996
