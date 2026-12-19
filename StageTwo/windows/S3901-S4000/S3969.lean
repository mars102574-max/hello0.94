import Direct300.Schedule

namespace Direct300.S3969

def slice : Slice := ⟨14137062565, 14140460295, 46201583395, 46213228407, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212359 := by decide +kernel

def plan : Schedule 14137062565 14140460295 46201583395 46213228407 :=
  .leaf slice bounds.1

end Direct300.S3969
