import Direct300.Schedule

namespace Direct300.S3798

def slice : Slice := ⟨13555484316, 13558888685, 44210286786, 44221931793, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212774 := by decide +kernel

def plan : Schedule 13555484316 13558888685 44210286786 44221931793 :=
  .leaf slice bounds.1

end Direct300.S3798
