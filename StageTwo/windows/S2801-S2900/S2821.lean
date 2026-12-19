import Direct300.Schedule

namespace Direct300.S2821

def slice : Slice := ⟨10208355750, 10211805633, 32833112573, 32844757583, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215618 := by decide +kernel

def plan : Schedule 10208355750 10211805633 32833112573 32844757583 :=
  .leaf slice bounds.1

end Direct300.S2821
