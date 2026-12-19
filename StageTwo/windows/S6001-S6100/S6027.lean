import Direct300.Schedule

namespace Direct300.S6027

def slice : Slice := ⟨21060788714, 21064124395, 70165257402, 70176901351, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208481 := by decide +kernel

def plan : Schedule 21060788714 21064124395 70165257402 70176901351 :=
  .leaf slice bounds.1

end Direct300.S6027
