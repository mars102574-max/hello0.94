import Direct300.Schedule

namespace Direct300.S3156

def slice : Slice := ⟨11361116231, 11364548801, 36734190731, 36745835742, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214536 := by decide +kernel

def plan : Schedule 11361116231 11364548801 36734190731 36745835742 :=
  .leaf slice bounds.1

end Direct300.S3156
