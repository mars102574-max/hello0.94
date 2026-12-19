import Direct300.Schedule

namespace Direct300.S2663

def slice : Slice := ⟨9662569384, 9666028226, 30993201084, 31004846093, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216178 := by decide +kernel

def plan : Schedule 9662569384 9666028226 30993201084 31004846093 :=
  .leaf slice bounds.1

end Direct300.S2663
