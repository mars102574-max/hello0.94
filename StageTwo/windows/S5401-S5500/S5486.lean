import Direct300.Schedule

namespace Direct300.S5486

def slice : Slice := ⟨19252533628, 19255883017, 63865880773, 63877524725, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209337 := by decide +kernel

def plan : Schedule 19252533628 19255883017 63865880773 63877524725 :=
  .leaf slice bounds.1

end Direct300.S5486
