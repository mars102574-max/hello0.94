import Direct300.Schedule

namespace Direct300.S4046

def slice : Slice := ⟨14398577543, 14401972383, 47098249122, 47109894132, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212178 := by decide +kernel

def plan : Schedule 14398577543 14401972383 47098249122 47109894132 :=
  .leaf slice bounds.1

end Direct300.S4046
