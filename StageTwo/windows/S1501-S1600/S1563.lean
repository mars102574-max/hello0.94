import Direct300.Schedule

namespace Direct300.S1563

def slice : Slice := ⟨5815532767, 5819076647, 18183690713, 18195335720, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 221493 := by decide +kernel

def plan : Schedule 5815532767 5819076647 18183690713 18195335720 :=
  .leaf slice bounds.1

end Direct300.S1563
