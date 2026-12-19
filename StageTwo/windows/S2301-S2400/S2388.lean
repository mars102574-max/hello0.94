import Direct300.Schedule

namespace Direct300.S2388

def slice : Slice := ⟨8709078772, 8712554682, 27790823490, 27802468498, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217245 := by decide +kernel

def plan : Schedule 8709078772 8712554682 27790823490 27802468498 :=
  .leaf slice bounds.1

end Direct300.S2388
