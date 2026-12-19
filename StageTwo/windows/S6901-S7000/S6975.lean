import Direct300.Schedule

namespace Direct300.S6975

def slice : Slice := ⟨24212771267, 24216085872, 81203721442, 81215365390, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207163 := by decide +kernel

def plan : Schedule 24212771267 24216085872 81203721442 81215365390 :=
  .leaf slice bounds.1

end Direct300.S6975
