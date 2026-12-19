import Direct300.Schedule

namespace Direct300.S0993

def slice : Slice := ⟨3776498654, 3780114139, 11548656340, 11560288309, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225968 := by decide +kernel

def plan : Schedule 3776498654 3780114139 11548656340 11560288309 :=
  .leaf slice bounds.1

end Direct300.S0993
