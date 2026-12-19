import Direct300.Schedule

namespace Direct300.S1279

def slice : Slice := ⟨4804528798, 4808105753, 14876508034, 14888153044, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223560 := by decide +kernel

def plan : Schedule 4804528798 4808105753 14876508034 14888153044 :=
  .leaf slice bounds.1

end Direct300.S1279
