import Direct300.Schedule

namespace Direct300.S4639

def slice : Slice := ⟨16405438827, 16408812933, 54003455626, 54015099576, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210882 := by decide +kernel

def plan : Schedule 16405438827 16408812933 54003455626 54015099576 :=
  .leaf slice bounds.1

end Direct300.S4639
