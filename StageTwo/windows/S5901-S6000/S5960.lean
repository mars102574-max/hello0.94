import Direct300.Schedule

namespace Direct300.S5960

def slice : Slice := ⟨20837243003, 20840580308, 69385112793, 69396756744, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208582 := by decide +kernel

def plan : Schedule 20837243003 20840580308 69385112793 69396756744 :=
  .leaf slice bounds.1

end Direct300.S5960
