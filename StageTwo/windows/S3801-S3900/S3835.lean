import Direct300.Schedule

namespace Direct300.S3835

def slice : Slice := ⟨13681419593, 13684822498, 44641152135, 44652797141, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 212682 := by decide +kernel

def plan : Schedule 13681419593 13684822498 44641152135 44652797141 :=
  .leaf slice bounds.1

end Direct300.S3835
