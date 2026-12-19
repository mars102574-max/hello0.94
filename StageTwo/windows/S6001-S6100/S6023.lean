import Direct300.Schedule

namespace Direct300.S6023

def slice : Slice := ⟨21047445750, 21050781527, 70118681605, 70130325555, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208487 := by decide +kernel

def plan : Schedule 21047445750 21050781527 70118681605 70130325555 :=
  .leaf slice bounds.1

end Direct300.S6023
