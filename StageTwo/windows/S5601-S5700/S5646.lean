import Direct300.Schedule

namespace Direct300.S5646

def slice : Slice := ⟨19788100025, 19791445212, 65728912681, 65740556630, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209075 := by decide +kernel

def plan : Schedule 19788100025 19791445212 65728912681 65740556630 :=
  .leaf slice bounds.1

end Direct300.S5646
