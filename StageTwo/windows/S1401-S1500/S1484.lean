import Direct300.Schedule

namespace Direct300.S1484

def slice : Slice := ⟨5535229516, 5538781893, 17263734968, 17275379976, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222024 := by decide +kernel

def plan : Schedule 5535229516 5538781893 17263734968 17275379976 :=
  .leaf slice bounds.1

end Direct300.S1484
