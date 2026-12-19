import Direct300.Schedule

namespace Direct300.S5679

def slice : Slice := ⟨19898477571, 19901821907, 66113163010, 66124806958, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209021 := by decide +kernel

def plan : Schedule 19898477571 19901821907 66113163010 66124806958 :=
  .leaf slice bounds.1

end Direct300.S5679
