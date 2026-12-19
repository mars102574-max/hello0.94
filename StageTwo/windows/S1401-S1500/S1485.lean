import Direct300.Schedule

namespace Direct300.S1485

def slice : Slice := ⟨5538781893, 5542334159, 17275379976, 17287024984, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222017 := by decide +kernel

def plan : Schedule 5538781893 5542334159 17275379976 17287024984 :=
  .leaf slice bounds.1

end Direct300.S1485
