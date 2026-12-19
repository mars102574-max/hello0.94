import Direct300.Schedule

namespace Direct300.S1718

def slice : Slice := ⟨6363628854, 6367157346, 19988667176, 20000312182, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 220531 := by decide +kernel

def plan : Schedule 6363628854 6367157346 19988667176 20000312182 :=
  .leaf slice bounds.1

end Direct300.S1718
