import Direct300.Schedule

namespace Direct300.S3083

def slice : Slice := ⟨11110406122, 11113842289, 35884105042, 35895750053, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214761 := by decide +kernel

def plan : Schedule 11110406122 11113842289 35884105042 35895750053 :=
  .leaf slice bounds.1

end Direct300.S3083
