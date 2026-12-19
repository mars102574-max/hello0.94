import Direct300.Schedule

namespace Direct300.S6607

def slice : Slice := ⟨22991573335, 22994895730, 76918748056, 76930392006, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207650 := by decide +kernel

def plan : Schedule 22991573335 22994895730 76918748056 76930392006 :=
  .leaf slice bounds.1

end Direct300.S6607
