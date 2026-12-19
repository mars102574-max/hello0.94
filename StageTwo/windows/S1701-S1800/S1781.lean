import Direct300.Schedule

namespace Direct300.S1781

def slice : Slice := ⟨6585742048, 6589264714, 20722302766, 20733947775, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220167 := by decide +kernel

def plan : Schedule 6585742048 6589264714 20722302766 20733947775 :=
  .leaf slice bounds.1

end Direct300.S1781
