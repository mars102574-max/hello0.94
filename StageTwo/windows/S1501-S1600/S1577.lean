import Direct300.Schedule

namespace Direct300.S1577

def slice : Slice := ⟨5865137604, 5868680028, 18346720843, 18358365853, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221402 := by decide +kernel

def plan : Schedule 5865137604 5868680028 18346720843 18358365853 :=
  .leaf slice bounds.1

end Direct300.S1577
