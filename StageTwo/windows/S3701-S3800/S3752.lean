import Direct300.Schedule

namespace Direct300.S3752

def slice : Slice := ⟨13398840123, 13402246334, 43674616351, 43686261359, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212889 := by decide +kernel

def plan : Schedule 13398840123 13402246334 43674616351 43686261359 :=
  .leaf slice bounds.1

end Direct300.S3752
