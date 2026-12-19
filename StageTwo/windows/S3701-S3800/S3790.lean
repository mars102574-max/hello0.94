import Direct300.Schedule

namespace Direct300.S3790

def slice : Slice := ⟨13528247925, 13531652614, 44117126708, 44128771720, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212794 := by decide +kernel

def plan : Schedule 13528247925 13531652614 44117126708 44128771720 :=
  .leaf slice bounds.1

end Direct300.S3790
