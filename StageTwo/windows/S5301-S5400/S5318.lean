import Direct300.Schedule

namespace Direct300.S5318

def slice : Slice := ⟨18689453400, 18692807346, 61909697274, 61921341223, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209622 := by decide +kernel

def plan : Schedule 18689453400 18692807346 61909697274 61921341223 :=
  .leaf slice bounds.1

end Direct300.S5318
