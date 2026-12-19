import Direct300.Schedule

namespace Direct300.S8170

def slice : Slice := ⟨28159894305, 28163186387, 95118240980, 95129884928, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205756 := by decide +kernel

def plan : Schedule 28159894305 28163186387 95118240980 95129884928 :=
  .leaf slice bounds.1

end Direct300.S8170
