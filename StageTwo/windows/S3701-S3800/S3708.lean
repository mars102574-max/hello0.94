import Direct300.Schedule

namespace Direct300.S3708

def slice : Slice := ⟨13248926743, 13252334739, 43162235936, 43173880945, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213000 := by decide +kernel

def plan : Schedule 13248926743 13252334739 43162235936 43173880945 :=
  .leaf slice bounds.1

end Direct300.S3708
