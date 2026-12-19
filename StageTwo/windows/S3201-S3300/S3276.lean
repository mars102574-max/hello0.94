import Direct300.Schedule

namespace Direct300.S3276

def slice : Slice := ⟨11772681940, 11776108789, 38131591865, 38143236871, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 214179 := by decide +kernel

def plan : Schedule 11772681940 11776108789 38131591865 38143236871 :=
  .leaf slice bounds.1

end Direct300.S3276
