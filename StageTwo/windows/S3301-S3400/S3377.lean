import Direct300.Schedule

namespace Direct300.S3377

def slice : Slice := ⟨12118560452, 12121982661, 39307737815, 39319382825, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213889 := by decide +kernel

def plan : Schedule 12118560452 12121982661 39307737815 39319382825 :=
  .leaf slice bounds.1

end Direct300.S3377
