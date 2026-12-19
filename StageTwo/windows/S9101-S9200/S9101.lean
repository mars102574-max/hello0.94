import Direct300.Schedule

namespace Direct300.S9101

def slice : Slice := ⟨31217617794, 31220894678, 105958757874, 105970401825, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204806 := by decide +kernel

def plan : Schedule 31217617794 31220894678 105958757874 105970401825 :=
  .leaf slice bounds.1

end Direct300.S9101
