import Direct300.Schedule

namespace Direct300.S4195

def slice : Slice := ⟨14904004616, 14907394031, 48833355526, 48845000535, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211839 := by decide +kernel

def plan : Schedule 14904004616 14907394031 48833355526 48845000535 :=
  .leaf slice bounds.1

end Direct300.S4195
