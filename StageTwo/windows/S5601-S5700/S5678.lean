import Direct300.Schedule

namespace Direct300.S5678

def slice : Slice := ⟨19895133209, 19898477571, 66101519062, 66113163010, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209023 := by decide +kernel

def plan : Schedule 19895133209 19898477571 66101519062 66113163010 :=
  .leaf slice bounds.1

end Direct300.S5678
