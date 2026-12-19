import Direct300.Schedule

namespace Direct300.S4405

def slice : Slice := ⟨15615001630, 15618383436, 51278771468, 51290415414, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 211363 := by decide +kernel

def plan : Schedule 15615001630 15618383436 51278771468 51290415414 :=
  .leaf slice bounds.1

end Direct300.S4405
