import Direct300.Schedule

namespace Direct300.S3825

def slice : Slice := ⟨13647388369, 13650791669, 44524702039, 44536347048, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212707 := by decide +kernel

def plan : Schedule 13647388369 13650791669 44524702039 44536347048 :=
  .leaf slice bounds.1

end Direct300.S3825
