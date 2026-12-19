import Direct300.Schedule

namespace Direct300.S2101

def slice : Slice := ⟨7708642300, 7712138473, 24448705783, 24460350793, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218511 := by decide +kernel

def plan : Schedule 7708642300 7712138473 24448705783 24460350793 :=
  .leaf slice bounds.1

end Direct300.S2101
