import Direct300.Schedule

namespace Direct300.S9076

def slice : Slice := ⟨31135690693, 31138967962, 105667659140, 105679303089, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204830 := by decide +kernel

def plan : Schedule 31135690693 31138967962 105667659140 105679303089 :=
  .leaf slice bounds.1

end Direct300.S9076
