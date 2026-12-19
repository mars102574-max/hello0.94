import Direct300.Schedule

namespace Direct300.S2892

def slice : Slice := ⟨10453162073, 10456608106, 33659908243, 33671553253, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215378 := by decide +kernel

def plan : Schedule 10453162073 10456608106 33659908243 33671553253 :=
  .leaf slice bounds.1

end Direct300.S2892
