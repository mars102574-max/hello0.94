import Direct300.Schedule

namespace Direct300.S0505

def slice : Slice := ⟨1986687006, 1990421057, 5872255167, 5883887136, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 233379 := by decide +kernel

def plan : Schedule 1986687006 1990421057 5872255167 5883887136 :=
  .leaf slice bounds.1

end Direct300.S0505
