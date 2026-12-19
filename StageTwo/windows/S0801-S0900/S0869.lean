import Direct300.Schedule

namespace Direct300.S0869

def slice : Slice := ⟨3326787301, 3330425594, 10106292107, 10117924077, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227394 := by decide +kernel

def plan : Schedule 3326787301 3330425594 10106292107 10117924077 :=
  .leaf slice bounds.1

end Direct300.S0869
