import Direct300.Schedule

namespace Direct300.S6660

def slice : Slice := ⟨23167630309, 23170951554, 77535877376, 77547521326, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207578 := by decide +kernel

def plan : Schedule 23167630309 23170951554 77535877376 77547521326 :=
  .leaf slice bounds.1

end Direct300.S6660
