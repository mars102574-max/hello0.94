import Direct300.Schedule

namespace Direct300.S0870

def slice : Slice := ⟨3330425594, 3334063689, 10117924077, 10129556046, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227381 := by decide +kernel

def plan : Schedule 3330425594 3334063689 10117924077 10129556046 :=
  .leaf slice bounds.1

end Direct300.S0870
