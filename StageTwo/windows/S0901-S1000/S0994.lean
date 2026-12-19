import Direct300.Schedule

namespace Direct300.S0994

def slice : Slice := ⟨3780114139, 3783729453, 11560288309, 11571920278, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225958 := by decide +kernel

def plan : Schedule 3780114139 3783729453 11560288309 11571920278 :=
  .leaf slice bounds.1

end Direct300.S0994
