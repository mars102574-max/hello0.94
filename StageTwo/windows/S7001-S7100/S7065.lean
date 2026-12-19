import Direct300.Schedule

namespace Direct300.S7065

def slice : Slice := ⟨24511003817, 24514316585, 82251676888, 82263320836, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207048 := by decide +kernel

def plan : Schedule 24511003817 24514316585 82251676888 82263320836 :=
  .leaf slice bounds.1

end Direct300.S7065
