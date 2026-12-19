import Direct300.Schedule

namespace Direct300.S3961

def slice : Slice := ⟨14109879365, 14113277398, 46108423321, 46120068330, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212378 := by decide +kernel

def plan : Schedule 14109879365 14113277398 46108423321 46120068330 :=
  .leaf slice bounds.1

end Direct300.S3961
