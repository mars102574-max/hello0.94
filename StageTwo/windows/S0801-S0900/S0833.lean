import Direct300.Schedule

namespace Direct300.S0833

def slice : Slice := ⟨3195674844, 3199320430, 9687541199, 9699173169, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227850 := by decide +kernel

def plan : Schedule 3195674844 3199320430 9687541199 9699173169 :=
  .leaf slice bounds.1

end Direct300.S0833
