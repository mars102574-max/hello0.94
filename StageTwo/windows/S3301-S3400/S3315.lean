import Direct300.Schedule

namespace Direct300.S3315

def slice : Slice := ⟨11906294613, 11909719653, 38585747230, 38597392241, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214065 := by decide +kernel

def plan : Schedule 11906294613 11909719653 38585747230 38597392241 :=
  .leaf slice bounds.1

end Direct300.S3315
