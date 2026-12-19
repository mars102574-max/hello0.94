import Direct300.Schedule

namespace Direct300.S3902

def slice : Slice := ⟨13909327790, 13912728083, 45421367764, 45433012772, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212519 := by decide +kernel

def plan : Schedule 13909327790 13912728083 45421367764 45433012772 :=
  .leaf slice bounds.1

end Direct300.S3902
