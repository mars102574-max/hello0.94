import Direct300.Schedule

namespace Direct300.S9142

def slice : Slice := ⟨31351957409, 31355233662, 106436159802, 106447803750, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204766 := by decide +kernel

def plan : Schedule 31351957409 31355233662 106436159802 106447803750 :=
  .leaf slice bounds.1

end Direct300.S9142
