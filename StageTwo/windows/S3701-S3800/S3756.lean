import Direct300.Schedule

namespace Direct300.S3756

def slice : Slice := ⟨13412464727, 13415870777, 43721196387, 43732841396, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212879 := by decide +kernel

def plan : Schedule 13412464727 13415870777 43721196387 43732841396 :=
  .leaf slice bounds.1

end Direct300.S3756
