import Direct300.Schedule

namespace Direct300.S3757

def slice : Slice := ⟨13415870777, 13419276788, 43732841396, 43744486409, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 212876 := by decide +kernel

def plan : Schedule 13415870777 13419276788 43732841396 43744486409 :=
  .leaf slice bounds.1

end Direct300.S3757
