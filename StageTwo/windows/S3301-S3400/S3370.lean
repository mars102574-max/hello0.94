import Direct300.Schedule

namespace Direct300.S3370

def slice : Slice := ⟨12094603720, 12098026246, 39226222748, 39237867758, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213908 := by decide +kernel

def plan : Schedule 12094603720 12098026246 39226222748 39237867758 :=
  .leaf slice bounds.1

end Direct300.S3370
