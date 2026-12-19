import Direct300.Schedule

namespace Direct300.S5441

def slice : Slice := ⟨19101783450, 19105134045, 63341903050, 63353547002, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209413 := by decide +kernel

def plan : Schedule 19101783450 19105134045 63341903050 63353547002 :=
  .leaf slice bounds.1

end Direct300.S5441
