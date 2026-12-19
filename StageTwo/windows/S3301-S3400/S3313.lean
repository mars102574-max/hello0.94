import Direct300.Schedule

namespace Direct300.S3313

def slice : Slice := ⟨11899444395, 11902869527, 38562457211, 38574102221, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214071 := by decide +kernel

def plan : Schedule 11899444395 11902869527 38562457211 38574102221 :=
  .leaf slice bounds.1

end Direct300.S3313
