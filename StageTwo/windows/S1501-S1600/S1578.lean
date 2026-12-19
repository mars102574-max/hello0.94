import Direct300.Schedule

namespace Direct300.S1578

def slice : Slice := ⟨5868680028, 5872222348, 18358365853, 18370010863, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221395 := by decide +kernel

def plan : Schedule 5868680028 5872222348 18358365853 18370010863 :=
  .leaf slice bounds.1

end Direct300.S1578
