import Direct300.Schedule

namespace Direct300.S0421

def slice : Slice := ⟨1671662159, 1675429404, 4895169718, 4906801686, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 235453 := by decide +kernel

def plan : Schedule 1671662159 1675429404 4895169718 4906801686 :=
  .leaf slice bounds.1

end Direct300.S0421
