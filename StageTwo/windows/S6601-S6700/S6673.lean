import Direct300.Schedule

namespace Direct300.S6673

def slice : Slice := ⟨23210804803, 23214125766, 77687248720, 77698892666, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 207561 := by decide +kernel

def plan : Schedule 23210804803 23214125766 77687248720 77698892666 :=
  .leaf slice bounds.1

end Direct300.S6673
