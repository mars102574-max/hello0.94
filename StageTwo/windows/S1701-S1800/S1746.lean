import Direct300.Schedule

namespace Direct300.S1746

def slice : Slice := ⟨6462391191, 6465917066, 20314727436, 20326372447, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220368 := by decide +kernel

def plan : Schedule 6462391191 6465917066 20314727436 20326372447 :=
  .leaf slice bounds.1

end Direct300.S1746
