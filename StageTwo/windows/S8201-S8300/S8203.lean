import Direct300.Schedule

namespace Direct300.S8203

def slice : Slice := ⟨28268523902, 28271815414, 95502491310, 95514135259, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205720 := by decide +kernel

def plan : Schedule 28268523902 28271815414 95502491310 95514135259 :=
  .leaf slice bounds.1

end Direct300.S8203
