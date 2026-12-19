import Direct300.Schedule

namespace Direct300.S5925

def slice : Slice := ⟨20720421954, 20723760115, 68977574562, 68989218513, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208636 := by decide +kernel

def plan : Schedule 20720421954 20723760115 68977574562 68989218513 :=
  .leaf slice bounds.1

end Direct300.S5925
