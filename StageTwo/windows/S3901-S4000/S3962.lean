import Direct300.Schedule

namespace Direct300.S3962

def slice : Slice := ⟨14113277398, 14116675393, 46120068330, 46131713340, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212375 := by decide +kernel

def plan : Schedule 14113277398 14116675393 46120068330 46131713340 :=
  .leaf slice bounds.1

end Direct300.S3962
