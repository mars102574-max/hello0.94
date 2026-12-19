import Direct300.Schedule

namespace Direct300.S2952

def slice : Slice := ⟨10659830066, 10663272925, 34358608806, 34370253816, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215179 := by decide +kernel

def plan : Schedule 10659830066 10663272925 34358608806 34370253816 :=
  .leaf slice bounds.1

end Direct300.S2952
