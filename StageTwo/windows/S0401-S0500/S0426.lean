import Direct300.Schedule

namespace Direct300.S0426

def slice : Slice := ⟨1690494033, 1694259107, 4953329566, 4964961535, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 235318 := by decide +kernel

def plan : Schedule 1690494033 1694259107 4953329566 4964961535 :=
  .leaf slice bounds.1

end Direct300.S0426
