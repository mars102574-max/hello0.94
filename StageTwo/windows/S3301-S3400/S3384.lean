import Direct300.Schedule

namespace Direct300.S3384

def slice : Slice := ⟨12142514968, 12145936861, 39389252880, 39400897889, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213869 := by decide +kernel

def plan : Schedule 12142514968 12145936861 39389252880 39400897889 :=
  .leaf slice bounds.1

end Direct300.S3384
