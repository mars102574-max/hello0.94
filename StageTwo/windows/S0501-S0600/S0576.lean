import Direct300.Schedule

namespace Direct300.S0576

def slice : Slice := ⟨2250956661, 2254667060, 6698125007, 6709756979, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 231900 := by decide +kernel

def plan : Schedule 2250956661 2254667060 6698125007 6709756979 :=
  .leaf slice bounds.1

end Direct300.S0576
