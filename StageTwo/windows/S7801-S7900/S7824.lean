import Direct300.Schedule

namespace Direct300.S7824

def slice : Slice := ⟨27019777850, 27023076066, 91089434483, 91101078433, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206139 := by decide +kernel

def plan : Schedule 27019777850 27023076066 91089434483 91101078433 :=
  .leaf slice bounds.1

end Direct300.S7824
