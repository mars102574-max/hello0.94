import Direct300.Schedule

namespace Direct300.S0025

def slice : Slice := ⟨112916166, 117310260, 282224208, 293919642, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 274631 := by decide +kernel

def plan : Schedule 112916166 117310260 282224208 293919642 :=
  .leaf slice bounds.1

end Direct300.S0025
