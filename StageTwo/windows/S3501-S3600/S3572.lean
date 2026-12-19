import Direct300.Schedule

namespace Direct300.S3572

def slice : Slice := ⟨12785053730, 12788467392, 41578514655, 41590159663, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213354 := by decide +kernel

def plan : Schedule 12785053730 12788467392 41578514655 41590159663 :=
  .leaf slice bounds.1

end Direct300.S3572
