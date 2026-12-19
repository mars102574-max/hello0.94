import Direct300.Schedule

namespace Direct300.S3215

def slice : Slice := ⟨11563555166, 11566984894, 37421246289, 37432891297, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214358 := by decide +kernel

def plan : Schedule 11563555166 11566984894 37421246289 37432891297 :=
  .leaf slice bounds.1

end Direct300.S3215
