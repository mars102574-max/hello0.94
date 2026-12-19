import Direct300.Schedule

namespace Direct300.S3374

def slice : Slice := ⟨12108293552, 12111715897, 39272802785, 39284447795, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213897 := by decide +kernel

def plan : Schedule 12108293552 12111715897 39272802785 39284447795 :=
  .leaf slice bounds.1

end Direct300.S3374
