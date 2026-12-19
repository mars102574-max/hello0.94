import Direct300.Schedule

namespace Direct300.S6605

def slice : Slice := ⟨22984928480, 22988250919, 76895460159, 76907104109, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207653 := by decide +kernel

def plan : Schedule 22984928480 22988250919 76895460159 76907104109 :=
  .leaf slice bounds.1

end Direct300.S6605
