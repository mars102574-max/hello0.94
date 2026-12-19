import Direct300.Schedule

namespace Direct300.S5642

def slice : Slice := ⟨19774719018, 19778064309, 65682336881, 65693980832, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209081 := by decide +kernel

def plan : Schedule 19774719018 19778064309 65682336881 65693980832 :=
  .leaf slice bounds.1

end Direct300.S5642
