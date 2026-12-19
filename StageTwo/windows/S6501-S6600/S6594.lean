import Direct300.Schedule

namespace Direct300.S6594

def slice : Slice := ⟨22948380216, 22951702895, 76767376714, 76779020665, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207668 := by decide +kernel

def plan : Schedule 22948380216 22951702895 76767376714 76779020665 :=
  .leaf slice bounds.1

end Direct300.S6594
