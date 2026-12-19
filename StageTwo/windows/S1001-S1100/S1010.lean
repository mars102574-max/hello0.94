import Direct300.Schedule

namespace Direct300.S1010

def slice : Slice := ⟨3837938766, 3841551368, 11746399823, 11758031792, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225788 := by decide +kernel

def plan : Schedule 3837938766 3841551368 11746399823 11758031792 :=
  .leaf slice bounds.1

end Direct300.S1010
