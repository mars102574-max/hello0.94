import Direct300.Schedule

namespace Direct300.S0779

def slice : Slice := ⟨2998497731, 3002154928, 9059414840, 9071046810, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 228575 := by decide +kernel

def plan : Schedule 2998497731 3002154928 9059414840 9071046810 :=
  .leaf slice bounds.1

end Direct300.S0779
