import Direct300.Schedule

namespace Direct300.S6974

def slice : Slice := ⟨24209456640, 24212771267, 81192077488, 81203721442, 11643954⟩

theorem bounds : slice.Valid ∧ slice.pages = 207165 := by decide +kernel

def plan : Schedule 24209456640 24212771267 81192077488 81203721442 :=
  .leaf slice bounds.1

end Direct300.S6974
