import Direct300.Schedule

namespace Direct300.S4417

def slice : Slice := ⟨15655581079, 15658962480, 51418498860, 51430142809, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211338 := by decide +kernel

def plan : Schedule 15655581079 15658962480 51418498860 51430142809 :=
  .leaf slice bounds.1

end Direct300.S4417
