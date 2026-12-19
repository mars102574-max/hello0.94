import Direct300.Schedule

namespace Direct300.S9068

def slice : Slice := ⟨31109471982, 31112749375, 105574507545, 105586151495, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204838 := by decide +kernel

def plan : Schedule 31109471982 31112749375 105574507545 105586151495 :=
  .leaf slice bounds.1

end Direct300.S9068
