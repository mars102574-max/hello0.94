import Direct300.Schedule

namespace Direct300.S3924

def slice : Slice := ⟨13984125339, 13987524785, 45677557973, 45689202983, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212466 := by decide +kernel

def plan : Schedule 13984125339 13987524785 45677557973 45689202983 :=
  .leaf slice bounds.1

end Direct300.S3924
