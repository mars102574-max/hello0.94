import Direct300.Schedule

namespace Direct300.S3913

def slice : Slice := ⟨13946728894, 13950128763, 45549462867, 45561107877, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212492 := by decide +kernel

def plan : Schedule 13946728894 13950128763 45549462867 45561107877 :=
  .leaf slice bounds.1

end Direct300.S3913
