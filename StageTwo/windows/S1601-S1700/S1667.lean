import Direct300.Schedule

namespace Direct300.S1667

def slice : Slice := ⟨6183549284, 6187082667, 19394771691, 19406416703, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 220837 := by decide +kernel

def plan : Schedule 6183549284 6187082667 19394771691 19406416703 :=
  .leaf slice bounds.1

end Direct300.S1667
