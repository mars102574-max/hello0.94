import Direct300.Schedule

namespace Direct300.S3164

def slice : Slice := ⟨11388575428, 11392007609, 36827350807, 36838995816, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214512 := by decide +kernel

def plan : Schedule 11388575428 11392007609 36827350807 36838995816 :=
  .leaf slice bounds.1

end Direct300.S3164
