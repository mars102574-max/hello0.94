import Direct300.Schedule

namespace Direct300.S2113

def slice : Slice := ⟨7750591382, 7754086649, 24588445896, 24600090908, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 218455 := by decide +kernel

def plan : Schedule 7750591382 7754086649 24588445896 24600090908 :=
  .leaf slice bounds.1

end Direct300.S2113
