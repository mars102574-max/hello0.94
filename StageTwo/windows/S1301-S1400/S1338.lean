import Direct300.Schedule

namespace Direct300.S1338

def slice : Slice := ⟨5015350075, 5018919538, 15563563592, 15575208598, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 223092 := by decide +kernel

def plan : Schedule 5015350075 5018919538 15563563592 15575208598 :=
  .leaf slice bounds.1

end Direct300.S1338
