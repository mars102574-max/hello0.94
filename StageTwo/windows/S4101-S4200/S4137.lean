import Direct300.Schedule

namespace Direct300.S4137

def slice : Slice := ⟨14707357143, 14710748645, 48157944980, 48169589990, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211969 := by decide +kernel

def plan : Schedule 14707357143 14710748645 48157944980 48169589990 :=
  .leaf slice bounds.1

end Direct300.S4137
