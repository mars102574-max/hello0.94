import Direct300.Schedule

namespace Direct300.S1576

def slice : Slice := ⟨5861595077, 5865137604, 18335075833, 18346720843, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221408 := by decide +kernel

def plan : Schedule 5861595077 5865137604 18335075833 18346720843 :=
  .leaf slice bounds.1

end Direct300.S1576
