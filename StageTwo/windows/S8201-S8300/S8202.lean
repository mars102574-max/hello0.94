import Direct300.Schedule

namespace Direct300.S8202

def slice : Slice := ⟨28265232372, 28268523902, 95490847360, 95502491310, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205721 := by decide +kernel

def plan : Schedule 28265232372 28268523902 95490847360 95502491310 :=
  .leaf slice bounds.1

end Direct300.S8202
