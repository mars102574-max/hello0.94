import Direct300.Schedule

namespace Direct300.S5643

def slice : Slice := ⟨19778064309, 19781409573, 65693980832, 65705624779, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209079 := by decide +kernel

def plan : Schedule 19778064309 19781409573 65693980832 65705624779 :=
  .leaf slice bounds.1

end Direct300.S5643
