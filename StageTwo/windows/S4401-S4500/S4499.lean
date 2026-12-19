import Direct300.Schedule

namespace Direct300.S4499

def slice : Slice := ⟨15932744627, 15936123288, 52373302712, 52384946661, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211167 := by decide +kernel

def plan : Schedule 15932744627 15936123288 52373302712 52384946661 :=
  .leaf slice bounds.1

end Direct300.S4499
