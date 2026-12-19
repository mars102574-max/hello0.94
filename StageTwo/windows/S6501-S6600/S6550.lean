import Direct300.Schedule

namespace Direct300.S6550

def slice : Slice := ⟨22802160676, 22805484319, 76255042943, 76266686891, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207728 := by decide +kernel

def plan : Schedule 22802160676 22805484319 76255042943 76266686891 :=
  .leaf slice bounds.1

end Direct300.S6550
