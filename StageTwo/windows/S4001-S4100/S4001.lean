import Direct300.Schedule

namespace Direct300.S4001

def slice : Slice := ⟨14245771150, 14249167671, 46574223698, 46585868707, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212283 := by decide +kernel

def plan : Schedule 14245771150 14249167671 46574223698 46585868707 :=
  .leaf slice bounds.1

end Direct300.S4001
