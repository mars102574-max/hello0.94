import Direct300.Schedule

namespace Direct300.S1335

def slice : Slice := ⟨5004640939, 5008210775, 15528628561, 15540273571, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223115 := by decide +kernel

def plan : Schedule 5004640939 5008210775 15528628561 15540273571 :=
  .leaf slice bounds.1

end Direct300.S1335
