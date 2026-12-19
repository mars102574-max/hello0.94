import Direct300.Schedule

namespace Direct300.S7485

def slice : Slice := ⟨25900619893, 25903924411, 87142135636, 87153779586, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206533 := by decide +kernel

def plan : Schedule 25900619893 25903924411 87142135636 87153779586 :=
  .leaf slice bounds.1

end Direct300.S7485
