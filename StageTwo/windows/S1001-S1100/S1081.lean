import Direct300.Schedule

namespace Direct300.S1081

def slice : Slice := ⟨4094026280, 4097627390, 12572269667, 12583901635, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 225070 := by decide +kernel

def plan : Schedule 4094026280 4097627390 12572269667 12583901635 :=
  .leaf slice bounds.1

end Direct300.S1081
