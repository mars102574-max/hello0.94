import Direct300.Schedule

namespace Direct300.S1011

def slice : Slice := ⟨3841551368, 3845163803, 11758031792, 11769663763, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225778 := by decide +kernel

def plan : Schedule 3841551368 3845163803 11758031792 11769663763 :=
  .leaf slice bounds.1

end Direct300.S1011
