import Direct300.Schedule

namespace Direct300.S5844

def slice : Slice := ⟨20449949061, 20453289224, 68034414659, 68046058610, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208761 := by decide +kernel

def plan : Schedule 20449949061 20453289224 68034414659 68046058610 :=
  .leaf slice bounds.1

end Direct300.S5844
