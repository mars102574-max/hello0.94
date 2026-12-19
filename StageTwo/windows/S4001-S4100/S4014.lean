import Direct300.Schedule

namespace Direct300.S4014

def slice : Slice := ⟨14289922998, 14293319031, 46725608821, 46737253829, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212253 := by decide +kernel

def plan : Schedule 14289922998 14293319031 46725608821 46737253829 :=
  .leaf slice bounds.1

end Direct300.S4014
