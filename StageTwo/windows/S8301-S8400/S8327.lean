import Direct300.Schedule

namespace Direct300.S8327

def slice : Slice := ⟨28676540669, 28679830061, 96946341036, 96957984987, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205587 := by decide +kernel

def plan : Schedule 28676540669 28679830061 96946341036 96957984987 :=
  .leaf slice bounds.1

end Direct300.S8327
