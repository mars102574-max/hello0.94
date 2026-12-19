import Direct300.Schedule

namespace Direct300.S3048

def slice : Slice := ⟨10990108731, 10993546655, 35476529713, 35488174723, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214871 := by decide +kernel

def plan : Schedule 10990108731 10993546655 35476529713 35488174723 :=
  .leaf slice bounds.1

end Direct300.S3048
