import Direct300.Schedule

namespace Direct300.S1666

def slice : Slice := ⟨6180015804, 6183549284, 19383126682, 19394771691, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220843 := by decide +kernel

def plan : Schedule 6180015804 6183549284 19383126682 19394771691 :=
  .leaf slice bounds.1

end Direct300.S1666
