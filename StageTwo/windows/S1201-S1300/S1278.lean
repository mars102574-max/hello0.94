import Direct300.Schedule

namespace Direct300.S1278

def slice : Slice := ⟨4800951713, 4804528798, 14864863024, 14876508034, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223568 := by decide +kernel

def plan : Schedule 4800951713 4804528798 14864863024 14876508034 :=
  .leaf slice bounds.1

end Direct300.S1278
