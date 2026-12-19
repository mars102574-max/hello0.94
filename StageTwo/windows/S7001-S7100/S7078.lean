import Direct300.Schedule

namespace Direct300.S7078

def slice : Slice := ⟨24554068224, 24557380729, 82403048227, 82414692176, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207032 := by decide +kernel

def plan : Schedule 24554068224 24557380729 82403048227 82414692176 :=
  .leaf slice bounds.1

end Direct300.S7078
