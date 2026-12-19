import Direct300.Schedule

namespace Direct300.S3688

def slice : Slice := ⟨13180758225, 13184167041, 42929335746, 42940980758, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213051 := by decide +kernel

def plan : Schedule 13180758225 13184167041 42929335746 42940980758 :=
  .leaf slice bounds.1

end Direct300.S3688
