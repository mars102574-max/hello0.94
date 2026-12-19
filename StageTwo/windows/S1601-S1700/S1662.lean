import Direct300.Schedule

namespace Direct300.S1662

def slice : Slice := ⟨6165880908, 6169414779, 19336546643, 19348191655, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 220867 := by decide +kernel

def plan : Schedule 6165880908 6169414779 19336546643 19348191655 :=
  .leaf slice bounds.1

end Direct300.S1662
