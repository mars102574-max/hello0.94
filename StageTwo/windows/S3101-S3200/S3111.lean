import Direct300.Schedule

namespace Direct300.S3111

def slice : Slice := ⟨11206599978, 11210034754, 36210165307, 36221810317, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214674 := by decide +kernel

def plan : Schedule 11206599978 11210034754 36210165307 36221810317 :=
  .leaf slice bounds.1

end Direct300.S3111
