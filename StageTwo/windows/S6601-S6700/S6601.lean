import Direct300.Schedule

namespace Direct300.S6601

def slice : Slice := ⟨22971638508, 22974961034, 76848884361, 76860528311, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207658 := by decide +kernel

def plan : Schedule 22971638508 22974961034 76848884361 76860528311 :=
  .leaf slice bounds.1

end Direct300.S6601
