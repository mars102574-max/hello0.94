import Direct300.Schedule

namespace Direct300.S1079

def slice : Slice := ⟨4086823591, 4090425013, 12549005727, 12560637695, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 225089 := by decide +kernel

def plan : Schedule 4086823591 4090425013 12549005727 12560637695 :=
  .leaf slice bounds.1

end Direct300.S1079
