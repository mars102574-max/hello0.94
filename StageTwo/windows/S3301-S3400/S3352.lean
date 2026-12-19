import Direct300.Schedule

namespace Direct300.S3352

def slice : Slice := ⟨12032990491, 12036413835, 39016612579, 39028257589, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213959 := by decide +kernel

def plan : Schedule 12032990491 12036413835 39016612579 39028257589 :=
  .leaf slice bounds.1

end Direct300.S3352
