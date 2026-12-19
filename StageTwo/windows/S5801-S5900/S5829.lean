import Direct300.Schedule

namespace Direct300.S5829

def slice : Slice := ⟨20399843628, 20403184165, 67859755421, 67871399371, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208784 := by decide +kernel

def plan : Schedule 20399843628 20403184165 67859755421 67871399371 :=
  .leaf slice bounds.1

end Direct300.S5829
