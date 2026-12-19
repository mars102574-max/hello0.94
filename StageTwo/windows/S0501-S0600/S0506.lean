import Direct300.Schedule

namespace Direct300.S0506

def slice : Slice := ⟨1990421057, 1994154750, 5883887136, 5895519105, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 233356 := by decide +kernel

def plan : Schedule 1990421057 1994154750 5883887136 5895519105 :=
  .leaf slice bounds.1

end Direct300.S0506
