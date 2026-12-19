import Direct300.Schedule

namespace Direct300.S7985

def slice : Slice := ⟨27550558599, 27553853926, 92964110338, 92975754290, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205958 := by decide +kernel

def plan : Schedule 27550558599 27553853926 92964110338 92975754290 :=
  .leaf slice bounds.1

end Direct300.S7985
