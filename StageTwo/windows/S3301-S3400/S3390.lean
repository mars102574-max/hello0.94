import Direct300.Schedule

namespace Direct300.S3390

def slice : Slice := ⟨12163045652, 12166467275, 39459122939, 39470767948, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213852 := by decide +kernel

def plan : Schedule 12163045652 12166467275 39459122939 39470767948 :=
  .leaf slice bounds.1

end Direct300.S3390
