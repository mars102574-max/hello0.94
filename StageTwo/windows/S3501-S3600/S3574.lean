import Direct300.Schedule

namespace Direct300.S3574

def slice : Slice := ⟨12791881012, 12795294589, 41601804673, 41613449681, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213349 := by decide +kernel

def plan : Schedule 12791881012 12795294589 41601804673 41613449681 :=
  .leaf slice bounds.1

end Direct300.S3574
