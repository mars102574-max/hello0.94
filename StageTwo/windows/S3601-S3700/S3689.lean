import Direct300.Schedule

namespace Direct300.S3689

def slice : Slice := ⟨13184167041, 13187575815, 42940980758, 42952625766, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213049 := by decide +kernel

def plan : Schedule 13184167041 13187575815 42940980758 42952625766 :=
  .leaf slice bounds.1

end Direct300.S3689
