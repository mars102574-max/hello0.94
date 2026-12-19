import Direct300.Schedule

namespace Direct300.S9322

def slice : Slice := ⟨31941437791, 31944711314, 108532070693, 108543714643, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204596 := by decide +kernel

def plan : Schedule 31941437791 31944711314 108532070693 108543714643 :=
  .leaf slice bounds.1

end Direct300.S9322
