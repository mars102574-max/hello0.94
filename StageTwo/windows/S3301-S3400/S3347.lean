import Direct300.Schedule

namespace Direct300.S3347

def slice : Slice := ⟨12015873088, 12019296660, 38958387530, 38970032541, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213974 := by decide +kernel

def plan : Schedule 12015873088 12019296660 38958387530 38970032541 :=
  .leaf slice bounds.1

end Direct300.S3347
