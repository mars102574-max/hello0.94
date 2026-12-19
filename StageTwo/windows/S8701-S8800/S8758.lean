import Direct300.Schedule

namespace Direct300.S8758

def slice : Slice := ⟨30092725212, 30096007491, 101964883228, 101976527179, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205143 := by decide +kernel

def plan : Schedule 30092725212 30096007491 101964883228 101976527179 :=
  .leaf slice bounds.1

end Direct300.S8758
