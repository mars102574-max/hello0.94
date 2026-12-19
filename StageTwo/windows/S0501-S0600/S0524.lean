import Direct300.Schedule

namespace Direct300.S0524

def slice : Slice := ⟨2057573519, 2061300900, 6093262587, 6104894556, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232962 := by decide +kernel

def plan : Schedule 2057573519 2061300900 6093262587 6104894556 :=
  .leaf slice bounds.1

end Direct300.S0524
