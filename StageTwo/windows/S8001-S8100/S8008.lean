import Direct300.Schedule

namespace Direct300.S8008

def slice : Slice := ⟨27626346617, 27629641535, 93231921177, 93243565124, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205933 := by decide +kernel

def plan : Schedule 27626346617 27629641535 93231921177 93243565124 :=
  .leaf slice bounds.1

end Direct300.S8008
