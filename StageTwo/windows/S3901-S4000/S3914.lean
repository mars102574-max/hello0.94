import Direct300.Schedule

namespace Direct300.S3914

def slice : Slice := ⟨13950128763, 13953528594, 45561107877, 45572752887, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212490 := by decide +kernel

def plan : Schedule 13950128763 13953528594 45561107877 45572752887 :=
  .leaf slice bounds.1

end Direct300.S3914
