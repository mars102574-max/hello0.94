import Direct300.Schedule

namespace Direct300.S1663

def slice : Slice := ⟨6169414779, 6172948552, 19348191655, 19359836665, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220861 := by decide +kernel

def plan : Schedule 6169414779 6172948552 19348191655 19359836665 :=
  .leaf slice bounds.1

end Direct300.S1663
