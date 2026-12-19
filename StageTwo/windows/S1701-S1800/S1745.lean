import Direct300.Schedule

namespace Direct300.S1745

def slice : Slice := ⟨6458865224, 6462391191, 20303082427, 20314727436, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220373 := by decide +kernel

def plan : Schedule 6458865224 6462391191 20303082427 20314727436 :=
  .leaf slice bounds.1

end Direct300.S1745
