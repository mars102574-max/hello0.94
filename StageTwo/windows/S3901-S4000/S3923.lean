import Direct300.Schedule

namespace Direct300.S3923

def slice : Slice := ⟨13980725854, 13984125339, 45665912962, 45677557973, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212468 := by decide +kernel

def plan : Schedule 13980725854 13984125339 45665912962 45677557973 :=
  .leaf slice bounds.1

end Direct300.S3923
