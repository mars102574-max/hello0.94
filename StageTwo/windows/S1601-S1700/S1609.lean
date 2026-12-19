import Direct300.Schedule

namespace Direct300.S1609

def slice : Slice := ⟨5978444160, 5981983306, 18719361146, 18731006156, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221197 := by decide +kernel

def plan : Schedule 5978444160 5981983306 18719361146 18731006156 :=
  .leaf slice bounds.1

end Direct300.S1609
