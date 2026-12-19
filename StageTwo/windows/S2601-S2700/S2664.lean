import Direct300.Schedule

namespace Direct300.S2664

def slice : Slice := ⟨9666028226, 9669487010, 31004846093, 31016491103, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216174 := by decide +kernel

def plan : Schedule 9666028226 9669487010 31004846093 31016491103 :=
  .leaf slice bounds.1

end Direct300.S2664
