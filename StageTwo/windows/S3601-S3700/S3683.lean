import Direct300.Schedule

namespace Direct300.S3683

def slice : Slice := ⟨13163713533, 13167122553, 42871110701, 42882755708, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213064 := by decide +kernel

def plan : Schedule 13163713533 13167122553 42871110701 42882755708 :=
  .leaf slice bounds.1

end Direct300.S3683
