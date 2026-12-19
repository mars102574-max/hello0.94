import Direct300.Schedule

namespace Direct300.S5293

def slice : Slice := ⟨18605595769, 18608950406, 61618598539, 61630242488, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209665 := by decide +kernel

def plan : Schedule 18605595769 18608950406 61618598539 61630242488 :=
  .leaf slice bounds.1

end Direct300.S5293
