import Direct300.Schedule

namespace Direct300.S7701

def slice : Slice := ⟨26613958071, 26617258539, 89657228707, 89668872657, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206280 := by decide +kernel

def plan : Schedule 26613958071 26617258539 89657228707 89668872657 :=
  .leaf slice bounds.1

end Direct300.S7701
