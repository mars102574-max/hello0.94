import Direct300.Schedule

namespace Direct300.S0795

def slice : Slice := ⟨3056986302, 3060639969, 9245526355, 9257158324, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 228355 := by decide +kernel

def plan : Schedule 3056986302 3060639969 9245526355 9257158324 :=
  .leaf slice bounds.1

end Direct300.S0795
