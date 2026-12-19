import Direct300.Schedule

namespace Direct300.S3575

def slice : Slice := ⟨12795294589, 12798708124, 41613449681, 41625094691, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213346 := by decide +kernel

def plan : Schedule 12795294589 12798708124 41613449681 41625094691 :=
  .leaf slice bounds.1

end Direct300.S3575
