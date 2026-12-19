import Direct300.Schedule

namespace Direct300.S7007

def slice : Slice := ⟨24318828464, 24322142414, 81576327819, 81587971770, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207122 := by decide +kernel

def plan : Schedule 24318828464 24322142414 81576327819 81587971770 :=
  .leaf slice bounds.1

end Direct300.S7007
