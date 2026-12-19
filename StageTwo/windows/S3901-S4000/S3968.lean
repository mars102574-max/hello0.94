import Direct300.Schedule

namespace Direct300.S3968

def slice : Slice := ⟨14133664798, 14137062565, 46189938387, 46201583395, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212361 := by decide +kernel

def plan : Schedule 14133664798 14137062565 46189938387 46201583395 :=
  .leaf slice bounds.1

end Direct300.S3968
