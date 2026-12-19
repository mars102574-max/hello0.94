import Direct300.Schedule

namespace Direct300.S7024

def slice : Slice := ⟨24375162824, 24378476426, 81774274959, 81785918909, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207101 := by decide +kernel

def plan : Schedule 24375162824 24378476426 81774274959 81785918909 :=
  .leaf slice bounds.1

end Direct300.S7024
