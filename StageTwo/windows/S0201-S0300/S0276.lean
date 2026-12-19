import Direct300.Schedule

namespace Direct300.S0276

def slice : Slice := ⟨1118886683, 1122742776, 3204968743, 3216629010, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 241006 := by decide +kernel

def plan : Schedule 1118886683 1122742776 3204968743 3216629010 :=
  .leaf slice bounds.1

end Direct300.S0276
