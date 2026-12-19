import Direct300.Schedule

namespace Direct300.S6549

def slice : Slice := ⟨22798837010, 22802160676, 76243398992, 76255042943, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207730 := by decide +kernel

def plan : Schedule 22798837010 22802160676 76243398992 76255042943 :=
  .leaf slice bounds.1

end Direct300.S6549
