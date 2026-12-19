import Direct300.Schedule

namespace Direct300.S3797

def slice : Slice := ⟨13552079906, 13555484316, 44198641774, 44210286786, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212776 := by decide +kernel

def plan : Schedule 13552079906 13555484316 44198641774 44210286786 :=
  .leaf slice bounds.1

end Direct300.S3797
