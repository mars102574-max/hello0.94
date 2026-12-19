import Direct300.Schedule

namespace Direct300.S3922

def slice : Slice := ⟨13977326331, 13980725854, 45654267953, 45665912962, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212471 := by decide +kernel

def plan : Schedule 13977326331 13980725854 45654267953 45665912962 :=
  .leaf slice bounds.1

end Direct300.S3922
