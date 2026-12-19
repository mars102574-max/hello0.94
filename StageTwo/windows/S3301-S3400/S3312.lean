import Direct300.Schedule

namespace Direct300.S3312

def slice : Slice := ⟨11896019217, 11899444395, 38550812202, 38562457211, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214074 := by decide +kernel

def plan : Schedule 11896019217 11899444395 38550812202 38562457211 :=
  .leaf slice bounds.1

end Direct300.S3312
