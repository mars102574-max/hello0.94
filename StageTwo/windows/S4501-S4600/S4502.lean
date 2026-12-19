import Direct300.Schedule

namespace Direct300.S4502

def slice : Slice := ⟨15942880511, 15946259073, 52408234560, 52419878510, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211161 := by decide +kernel

def plan : Schedule 15942880511 15946259073 52408234560 52419878510 :=
  .leaf slice bounds.1

end Direct300.S4502
