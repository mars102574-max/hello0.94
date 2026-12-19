import Direct300.Schedule

namespace Direct300.S3289

def slice : Slice := ⟨11817227348, 11820653592, 38282976986, 38294621996, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214141 := by decide +kernel

def plan : Schedule 11817227348 11820653592 38282976986 38294621996 :=
  .leaf slice bounds.1

end Direct300.S3289
