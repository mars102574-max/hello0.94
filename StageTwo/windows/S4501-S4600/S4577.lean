import Direct300.Schedule

namespace Direct300.S4577

def slice : Slice := ⟨16196181454, 16199557558, 53281530764, 53293174712, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211007 := by decide +kernel

def plan : Schedule 16196181454 16199557558 53281530764 53293174712 :=
  .leaf slice bounds.1

end Direct300.S4577
