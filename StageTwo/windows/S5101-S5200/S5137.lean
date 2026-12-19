import Direct300.Schedule

namespace Direct300.S5137

def slice : Slice := ⟨18081929032, 18085288066, 59802142433, 59813786381, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209940 := by decide +kernel

def plan : Schedule 18081929032 18085288066 59802142433 59813786381 :=
  .leaf slice bounds.1

end Direct300.S5137
