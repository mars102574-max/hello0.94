import Direct300.Schedule

namespace Direct300.S6303

def slice : Slice := ⟨21980537340, 21983866533, 73378987439, 73390631387, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208075 := by decide +kernel

def plan : Schedule 21980537340 21983866533 73378987439 73390631387 :=
  .leaf slice bounds.1

end Direct300.S6303
