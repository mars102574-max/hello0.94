import Direct300.Schedule

namespace Direct300.S3573

def slice : Slice := ⟨12788467392, 12791881012, 41590159663, 41601804673, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213352 := by decide +kernel

def plan : Schedule 12788467392 12791881012 41590159663 41601804673 :=
  .leaf slice bounds.1

end Direct300.S3573
