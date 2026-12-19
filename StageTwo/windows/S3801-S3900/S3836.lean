import Direct300.Schedule

namespace Direct300.S3836

def slice : Slice := ⟨13684822498, 13688225365, 44652797141, 44664442154, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 212680 := by decide +kernel

def plan : Schedule 13684822498 13688225365 44652797141 44664442154 :=
  .leaf slice bounds.1

end Direct300.S3836
