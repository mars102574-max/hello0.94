import Direct300.Schedule

namespace Direct300.S5391

def slice : Slice := ⟨18934219304, 18937571251, 62759705581, 62771349531, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209497 := by decide +kernel

def plan : Schedule 18934219304 18937571251 62759705581 62771349531 :=
  .leaf slice bounds.1

end Direct300.S5391
