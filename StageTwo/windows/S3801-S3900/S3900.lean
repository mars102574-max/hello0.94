import Direct300.Schedule

namespace Direct300.S3900

def slice : Slice := ⟨13902527088, 13905927458, 45398077748, 45409722755, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212524 := by decide +kernel

def plan : Schedule 13902527088 13905927458 45398077748 45409722755 :=
  .leaf slice bounds.1

end Direct300.S3900
