import Direct300.Schedule

namespace Direct300.S5227

def slice : Slice := ⟨18384128100, 18387484581, 60850097876, 60861741829, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 209781 := by decide +kernel

def plan : Schedule 18384128100 18387484581 60850097876 60861741829 :=
  .leaf slice bounds.1

end Direct300.S5227
