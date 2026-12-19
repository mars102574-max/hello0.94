import Direct300.Schedule

namespace Direct300.S3724

def slice : Slice := ⟨13303449792, 13306857137, 43348556085, 43360201095, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212960 := by decide +kernel

def plan : Schedule 13303449792 13306857137 43348556085 43360201095 :=
  .leaf slice bounds.1

end Direct300.S3724
