import Direct300.Schedule

namespace Direct300.S3967

def slice : Slice := ⟨14130266993, 14133664798, 46178293377, 46189938387, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212363 := by decide +kernel

def plan : Schedule 14130266993 14133664798 46178293377 46189938387 :=
  .leaf slice bounds.1

end Direct300.S3967
