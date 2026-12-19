import Direct300.Schedule

namespace Direct300.S0796

def slice : Slice := ⟨3060639969, 3064293418, 9257158324, 9268790294, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 228341 := by decide +kernel

def plan : Schedule 3060639969 3064293418 9257158324 9268790294 :=
  .leaf slice bounds.1

end Direct300.S0796
