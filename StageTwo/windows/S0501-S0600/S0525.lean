import Direct300.Schedule

namespace Direct300.S0525

def slice : Slice := ⟨2061300900, 2065027938, 6104894556, 6116526528, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 232940 := by decide +kernel

def plan : Schedule 2061300900 2065027938 6104894556 6116526528 :=
  .leaf slice bounds.1

end Direct300.S0525
