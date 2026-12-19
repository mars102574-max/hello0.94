import Direct300.Schedule

namespace Direct300.S0543

def slice : Slice := ⟨2128335668, 2132056638, 6314270011, 6325901980, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232561 := by decide +kernel

def plan : Schedule 2128335668 2132056638 6314270011 6325901980 :=
  .leaf slice bounds.1

end Direct300.S0543
