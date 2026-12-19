import Direct300.Schedule

namespace Direct300.S0042

def slice : Slice := ⟨186504290, 190772321, 481046594, 492742029, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 266752 := by decide +kernel

def plan : Schedule 186504290 190772321 481046594 492742029 :=
  .leaf slice bounds.1

end Direct300.S0042
