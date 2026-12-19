import Direct300.Schedule

namespace Direct300.S4041

def slice : Slice := ⟨14381602786, 14384997812, 47040024077, 47051669086, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212190 := by decide +kernel

def plan : Schedule 14381602786 14384997812 47040024077 47051669086 :=
  .leaf slice bounds.1

end Direct300.S4041
