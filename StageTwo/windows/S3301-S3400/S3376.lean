import Direct300.Schedule

namespace Direct300.S3376

def slice : Slice := ⟨12115138197, 12118560452, 39296092805, 39307737815, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213891 := by decide +kernel

def plan : Schedule 12115138197 12118560452 39296092805 39307737815 :=
  .leaf slice bounds.1

end Direct300.S3376
