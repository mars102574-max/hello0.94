import Direct300.Schedule

namespace Direct300.S3966

def slice : Slice := ⟨14126869150, 14130266993, 46166648368, 46178293377, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212366 := by decide +kernel

def plan : Schedule 14126869150 14130266993 46166648368 46178293377 :=
  .leaf slice bounds.1

end Direct300.S3966
