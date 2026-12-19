import Direct300.Schedule

namespace Direct300.S1683

def slice : Slice := ⟨6240071745, 6243603576, 19581091843, 19592736852, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220740 := by decide +kernel

def plan : Schedule 6240071745 6243603576 19581091843 19592736852 :=
  .leaf slice bounds.1

end Direct300.S1683
