import Direct300.Schedule

namespace Direct300.S3925

def slice : Slice := ⟨13987524785, 13990924193, 45689202983, 45700847993, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212463 := by decide +kernel

def plan : Schedule 13987524785 13990924193 45689202983 45700847993 :=
  .leaf slice bounds.1

end Direct300.S3925
