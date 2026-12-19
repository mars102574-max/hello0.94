import Direct300.Schedule

namespace Direct300.S2486

def slice : Slice := ⟨9049409341, 9052878934, 28932034416, 28943679425, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216850 := by decide +kernel

def plan : Schedule 9049409341 9052878934 28932034416 28943679425 :=
  .leaf slice bounds.1

end Direct300.S2486
