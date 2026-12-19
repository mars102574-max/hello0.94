import Direct300.Schedule

namespace Direct300.S4015

def slice : Slice := ⟨14293319031, 14296715027, 46737253829, 46748898839, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212250 := by decide +kernel

def plan : Schedule 14293319031 14296715027 46737253829 46748898839 :=
  .leaf slice bounds.1

end Direct300.S4015
