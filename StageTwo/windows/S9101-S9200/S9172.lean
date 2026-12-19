import Direct300.Schedule

namespace Direct300.S9172

def slice : Slice := ⟨31450238352, 31453514147, 106785478283, 106797122234, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204738 := by decide +kernel

def plan : Schedule 31450238352 31453514147 106785478283 106797122234 :=
  .leaf slice bounds.1

end Direct300.S9172
