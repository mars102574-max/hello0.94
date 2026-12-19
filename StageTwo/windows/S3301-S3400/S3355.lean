import Direct300.Schedule

namespace Direct300.S3355

def slice : Slice := ⟨12043260385, 12046683593, 39051547606, 39063192619, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 213951 := by decide +kernel

def plan : Schedule 12043260385 12046683593 39051547606 39063192619 :=
  .leaf slice bounds.1

end Direct300.S3355
