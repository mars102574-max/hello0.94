import Direct300.Schedule

namespace Direct300.S7077

def slice : Slice := ⟨24550755699, 24554068224, 82391404278, 82403048227, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207033 := by decide +kernel

def plan : Schedule 24550755699 24554068224 82391404278 82403048227 :=
  .leaf slice bounds.1

end Direct300.S7077
