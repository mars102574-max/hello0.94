import Direct300.Schedule

namespace Direct300.S2411

def slice : Slice := ⟨8789008094, 8792482497, 28058658706, 28070303716, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217151 := by decide +kernel

def plan : Schedule 8789008094 8792482497 28058658706 28070303716 :=
  .leaf slice bounds.1

end Direct300.S2411
