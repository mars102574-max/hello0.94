import Direct300.Schedule

namespace Direct300.S3965

def slice : Slice := ⟨14123471269, 14126869150, 46155003359, 46166648368, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212368 := by decide +kernel

def plan : Schedule 14123471269 14126869150 46155003359 46166648368 :=
  .leaf slice bounds.1

end Direct300.S3965
