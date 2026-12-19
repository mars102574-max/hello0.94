import Direct300.Schedule

namespace Direct300.S5236

def slice : Slice := ⟨18414335411, 18417691639, 60954893421, 60966537373, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209765 := by decide +kernel

def plan : Schedule 18414335411 18417691639 60954893421 60966537373 :=
  .leaf slice bounds.1

end Direct300.S5236
