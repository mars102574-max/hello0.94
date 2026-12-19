import Direct300.Schedule

namespace Direct300.S6805

def slice : Slice := ⟨23648986868, 23652305015, 79224250040, 79235893989, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207385 := by decide +kernel

def plan : Schedule 23648986868 23652305015 79224250040 79235893989 :=
  .leaf slice bounds.1

end Direct300.S6805
