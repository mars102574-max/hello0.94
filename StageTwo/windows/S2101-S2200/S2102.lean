import Direct300.Schedule

namespace Direct300.S2102

def slice : Slice := ⟨7712138473, 7715634570, 24460350793, 24471995803, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218507 := by decide +kernel

def plan : Schedule 7712138473 7715634570 24460350793 24471995803 :=
  .leaf slice bounds.1

end Direct300.S2102
