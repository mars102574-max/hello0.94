import Direct300.Schedule

namespace Direct300.S6670

def slice : Slice := ⟨23200841782, 23204162810, 77652316871, 77663960819, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207565 := by decide +kernel

def plan : Schedule 23200841782 23204162810 77652316871 77663960819 :=
  .leaf slice bounds.1

end Direct300.S6670
