import Direct300.Schedule

namespace Direct300.S3409

def slice : Slice := ⟨12228048807, 12231469578, 39680378115, 39692023126, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213799 := by decide +kernel

def plan : Schedule 12228048807 12231469578 39680378115 39692023126 :=
  .leaf slice bounds.1

end Direct300.S3409
