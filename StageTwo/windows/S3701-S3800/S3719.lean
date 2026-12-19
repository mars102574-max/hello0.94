import Direct300.Schedule

namespace Direct300.S3719

def slice : Slice := ⟨13286412459, 13289820007, 43290331038, 43301976048, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212972 := by decide +kernel

def plan : Schedule 13286412459 13289820007 43290331038 43301976048 :=
  .leaf slice bounds.1

end Direct300.S3719
