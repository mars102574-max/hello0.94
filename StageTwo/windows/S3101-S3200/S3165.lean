import Direct300.Schedule

namespace Direct300.S3165

def slice : Slice := ⟨11392007609, 11395439742, 36838995816, 36850640827, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214509 := by decide +kernel

def plan : Schedule 11392007609 11395439742 36838995816 36850640827 :=
  .leaf slice bounds.1

end Direct300.S3165
