import Direct300.Schedule

namespace Direct300.S1877

def slice : Slice := ⟨6923512241, 6927026447, 21840223672, 21851868683, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219638 := by decide +kernel

def plan : Schedule 6923512241 6927026447 21840223672 21851868683 :=
  .leaf slice bounds.1

end Direct300.S1877
