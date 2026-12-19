import Direct300.Schedule

namespace Direct300.S3222

def slice : Slice := ⟨11587562264, 11590991659, 37502761354, 37514406363, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214338 := by decide +kernel

def plan : Schedule 11587562264 11590991659 37502761354 37514406363 :=
  .leaf slice bounds.1

end Direct300.S3222
