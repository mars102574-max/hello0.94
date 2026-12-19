import Direct300.Schedule

namespace Direct300.S1483

def slice : Slice := ⟨5531677028, 5535229516, 17252089958, 17263734968, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222031 := by decide +kernel

def plan : Schedule 5531677028 5535229516 17252089958 17263734968 :=
  .leaf slice bounds.1

end Direct300.S1483
