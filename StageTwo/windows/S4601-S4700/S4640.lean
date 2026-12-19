import Direct300.Schedule

namespace Direct300.S4640

def slice : Slice := ⟨16408812933, 16412187007, 54015099576, 54026743525, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210880 := by decide +kernel

def plan : Schedule 16408812933 16412187007 54015099576 54026743525 :=
  .leaf slice bounds.1

end Direct300.S4640
