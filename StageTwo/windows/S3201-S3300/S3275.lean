import Direct300.Schedule

namespace Direct300.S3275

def slice : Slice := ⟨11769255043, 11772681940, 38119946853, 38131591865, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214182 := by decide +kernel

def plan : Schedule 11769255043 11772681940 38119946853 38131591865 :=
  .leaf slice bounds.1

end Direct300.S3275
