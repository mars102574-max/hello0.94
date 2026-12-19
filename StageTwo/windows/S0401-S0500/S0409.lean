import Direct300.Schedule

namespace Direct300.S0409

def slice : Slice := ⟨1626420741, 1630193315, 4755586083, 4767218051, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 235786 := by decide +kernel

def plan : Schedule 1626420741 1630193315 4755586083 4767218051 :=
  .leaf slice bounds.1

end Direct300.S0409
