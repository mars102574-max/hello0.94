import Direct300.Schedule

namespace Direct300.S4879

def slice : Slice := ⟨17214323170, 17217689804, 56798003486, 56809647435, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210415 := by decide +kernel

def plan : Schedule 17214323170 17217689804 56798003486 56809647435 :=
  .leaf slice bounds.1

end Direct300.S4879
