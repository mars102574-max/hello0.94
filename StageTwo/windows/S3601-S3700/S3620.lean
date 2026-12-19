import Direct300.Schedule

namespace Direct300.S3620

def slice : Slice := ⟨12948861789, 12952273425, 42137475105, 42149120114, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213228 := by decide +kernel

def plan : Schedule 12948861789 12952273425 42137475105 42149120114 :=
  .leaf slice bounds.1

end Direct300.S3620
