import Direct300.Schedule

namespace Direct300.S1525

def slice : Slice := ⟨5680787129, 5684335037, 17741180353, 17752825363, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221745 := by decide +kernel

def plan : Schedule 5680787129 5684335037 17741180353 17752825363 :=
  .leaf slice bounds.1

end Direct300.S1525
