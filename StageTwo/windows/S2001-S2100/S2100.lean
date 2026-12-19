import Direct300.Schedule

namespace Direct300.S2100

def slice : Slice := ⟨7705146052, 7708642300, 24437060774, 24448705783, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218516 := by decide +kernel

def plan : Schedule 7705146052 7708642300 24437060774 24448705783 :=
  .leaf slice bounds.1

end Direct300.S2100
