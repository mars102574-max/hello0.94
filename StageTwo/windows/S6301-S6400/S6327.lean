import Direct300.Schedule

namespace Direct300.S6327

def slice : Slice := ⟨22060431654, 22063760297, 73658442226, 73670086172, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208041 := by decide +kernel

def plan : Schedule 22060431654 22063760297 73658442226 73670086172 :=
  .leaf slice bounds.1

end Direct300.S6327
