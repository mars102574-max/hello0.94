import Direct300.Schedule

namespace Direct300.S6447

def slice : Slice := ⟨22459706859, 22463032789, 75055716154, 75067360104, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207871 := by decide +kernel

def plan : Schedule 22459706859 22463032789 75055716154 75067360104 :=
  .leaf slice bounds.1

end Direct300.S6447
