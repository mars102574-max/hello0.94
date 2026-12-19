import Direct300.Schedule

namespace Direct300.S3826

def slice : Slice := ⟨13650791669, 13654194929, 44536347048, 44547992057, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212704 := by decide +kernel

def plan : Schedule 13650791669 13654194929 44536347048 44547992057 :=
  .leaf slice bounds.1

end Direct300.S3826
