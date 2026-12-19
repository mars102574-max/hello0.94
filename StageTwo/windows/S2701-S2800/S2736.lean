import Direct300.Schedule

namespace Direct300.S2736

def slice : Slice := ⟨9914912577, 9918367210, 31843286771, 31854931781, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215915 := by decide +kernel

def plan : Schedule 9914912577 9918367210 31843286771 31854931781 :=
  .leaf slice bounds.1

end Direct300.S2736
