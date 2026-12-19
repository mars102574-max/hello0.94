import Direct300.Schedule

namespace Direct300.S4354

def slice : Slice := ⟨15442479169, 15445863022, 50684912025, 50696557037, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211491 := by decide +kernel

def plan : Schedule 15442479169 15445863022 50684912025 50696557037 :=
  .leaf slice bounds.1

end Direct300.S4354
