import Direct300.Schedule

namespace Direct300.S3707

def slice : Slice := ⟨13245518706, 13248926743, 43150590927, 43162235936, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213003 := by decide +kernel

def plan : Schedule 13245518706 13248926743 43150590927 43162235936 :=
  .leaf slice bounds.1

end Direct300.S3707
