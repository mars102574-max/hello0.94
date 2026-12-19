import Direct300.Schedule

namespace Direct300.S3216

def slice : Slice := ⟨11566984894, 11570414575, 37432891297, 37444536308, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214356 := by decide +kernel

def plan : Schedule 11566984894 11570414575 37432891297 37444536308 :=
  .leaf slice bounds.1

end Direct300.S3216
