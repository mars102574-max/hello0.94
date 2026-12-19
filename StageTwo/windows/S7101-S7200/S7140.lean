import Direct300.Schedule

namespace Direct300.S7140

def slice : Slice := ⟨24759405398, 24762716654, 83124973093, 83136617040, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206954 := by decide +kernel

def plan : Schedule 24759405398 24762716654 83124973093 83136617040 :=
  .leaf slice bounds.1

end Direct300.S7140
