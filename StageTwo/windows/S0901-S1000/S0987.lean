import Direct300.Schedule

namespace Direct300.S0987

def slice : Slice := ⟨3754802140, 3758418655, 11478864522, 11490496489, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 226033 := by decide +kernel

def plan : Schedule 3754802140 3758418655 11478864522 11490496489 :=
  .leaf slice bounds.1

end Direct300.S0987
