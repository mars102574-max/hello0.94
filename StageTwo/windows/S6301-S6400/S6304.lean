import Direct300.Schedule

namespace Direct300.S6304

def slice : Slice := ⟨21983866533, 21987195703, 73390631387, 73402275336, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208074 := by decide +kernel

def plan : Schedule 21983866533 21987195703 73390631387 73402275336 :=
  .leaf slice bounds.1

end Direct300.S6304
