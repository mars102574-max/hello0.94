import Direct300.Schedule

namespace Direct300.S5961

def slice : Slice := ⟨20840580308, 20843917588, 69396756744, 69408400693, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208580 := by decide +kernel

def plan : Schedule 20840580308 20843917588 69396756744 69408400693 :=
  .leaf slice bounds.1

end Direct300.S5961
