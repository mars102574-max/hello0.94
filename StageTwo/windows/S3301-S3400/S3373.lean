import Direct300.Schedule

namespace Direct300.S3373

def slice : Slice := ⟨12104871162, 12108293552, 39261157777, 39272802785, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213900 := by decide +kernel

def plan : Schedule 12104871162 12108293552 39261157777 39272802785 :=
  .leaf slice bounds.1

end Direct300.S3373
