import Direct300.Schedule

namespace Direct300.S1780

def slice : Slice := ⟨6582219292, 6585742048, 20710657758, 20722302766, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220173 := by decide +kernel

def plan : Schedule 6582219292 6585742048 20710657758 20722302766 :=
  .leaf slice bounds.1

end Direct300.S1780
