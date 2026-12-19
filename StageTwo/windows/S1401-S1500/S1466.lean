import Direct300.Schedule

namespace Direct300.S1466

def slice : Slice := ⟨5471267720, 5474822102, 17054124798, 17065769807, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222149 := by decide +kernel

def plan : Schedule 5471267720 5474822102 17054124798 17065769807 :=
  .leaf slice bounds.1

end Direct300.S1466
