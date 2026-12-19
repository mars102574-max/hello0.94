import Direct300.Schedule

namespace Direct300.S0701

def slice : Slice := ⟨2712522473, 2716198093, 8152121210, 8163753181, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229727 := by decide +kernel

def plan : Schedule 2712522473 2716198093 8152121210 8163753181 :=
  .leaf slice bounds.1

end Direct300.S0701
