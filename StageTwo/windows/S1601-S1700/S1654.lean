import Direct300.Schedule

namespace Direct300.S1654

def slice : Slice := ⟨6137606417, 6141141072, 19243386571, 19255031580, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220916 := by decide +kernel

def plan : Schedule 6137606417 6141141072 19243386571 19255031580 :=
  .leaf slice bounds.1

end Direct300.S1654
