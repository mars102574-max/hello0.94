import Direct300.Schedule

namespace Direct300.S9038

def slice : Slice := ⟨31011142992, 31014420850, 105225189062, 105236833013, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204867 := by decide +kernel

def plan : Schedule 31011142992 31014420850 105225189062 105236833013 :=
  .leaf slice bounds.1

end Direct300.S9038
