import Direct300.Schedule

namespace Direct300.S7220

def slice : Slice := ⟨25024242846, 25027552509, 84056489042, 84068132992, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206854 := by decide +kernel

def plan : Schedule 25024242846 25027552509 84056489042 84068132992 :=
  .leaf slice bounds.1

end Direct300.S7220
