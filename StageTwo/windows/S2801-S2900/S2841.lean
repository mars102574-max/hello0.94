import Direct300.Schedule

namespace Direct300.S2841

def slice : Slice := ⟨10277342990, 10280791778, 33066012761, 33077657772, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215550 := by decide +kernel

def plan : Schedule 10277342990 10280791778 33066012761 33077657772 :=
  .leaf slice bounds.1

end Direct300.S2841
