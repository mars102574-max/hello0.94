import Direct300.Schedule

namespace Direct300.S3288

def slice : Slice := ⟨11813801057, 11817227348, 38271331973, 38282976986, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 214144 := by decide +kernel

def plan : Schedule 11813801057 11817227348 38271331973 38282976986 :=
  .leaf slice bounds.1

end Direct300.S3288
