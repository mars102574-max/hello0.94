import Direct300.Schedule

namespace Direct300.S7958

def slice : Slice := ⟨27461578071, 27464873878, 92649723703, 92661367655, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205988 := by decide +kernel

def plan : Schedule 27461578071 27464873878 92649723703 92661367655 :=
  .leaf slice bounds.1

end Direct300.S7958
