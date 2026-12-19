import Direct300.Schedule

namespace Direct300.S4544

def slice : Slice := ⟨16084751739, 16088128919, 52897280434, 52908924382, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211074 := by decide +kernel

def plan : Schedule 16084751739 16088128919 52897280434 52908924382 :=
  .leaf slice bounds.1

end Direct300.S4544
