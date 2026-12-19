import Direct300.Schedule

namespace Direct300.S5390

def slice : Slice := ⟨18930867330, 18934219304, 62748061631, 62759705581, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209499 := by decide +kernel

def plan : Schedule 18930867330 18934219304 62748061631 62759705581 :=
  .leaf slice bounds.1

end Direct300.S5390
