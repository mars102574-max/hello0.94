import Direct300.Schedule

namespace Direct300.S3287

def slice : Slice := ⟨11810374721, 11813801057, 38259686967, 38271331973, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 214146 := by decide +kernel

def plan : Schedule 11810374721 11813801057 38259686967 38271331973 :=
  .leaf slice bounds.1

end Direct300.S3287
