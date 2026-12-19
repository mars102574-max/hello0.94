import Direct300.Schedule

namespace Direct300.S0415

def slice : Slice := ⟨1649049453, 1652819342, 4825377899, 4837009868, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 235619 := by decide +kernel

def plan : Schedule 1649049453 1652819342 4825377899 4837009868 :=
  .leaf slice bounds.1

end Direct300.S0415
