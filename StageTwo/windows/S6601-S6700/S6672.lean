import Direct300.Schedule

namespace Direct300.S6672

def slice : Slice := ⟨23207483817, 23210804803, 77675604769, 77687248720, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207562 := by decide +kernel

def plan : Schedule 23207483817 23210804803 77675604769 77687248720 :=
  .leaf slice bounds.1

end Direct300.S6672
