import Direct300.Schedule

namespace Direct300.S4000

def slice : Slice := ⟨14242374591, 14245771150, 46562578688, 46574223698, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212285 := by decide +kernel

def plan : Schedule 14242374591 14245771150 46562578688 46574223698 :=
  .leaf slice bounds.1

end Direct300.S4000
