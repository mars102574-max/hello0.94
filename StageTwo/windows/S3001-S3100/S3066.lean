import Direct300.Schedule

namespace Direct300.S3066

def slice : Slice := ⟨11051983644, 11055420661, 35686139882, 35697784891, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214814 := by decide +kernel

def plan : Schedule 11051983644 11055420661 35686139882 35697784891 :=
  .leaf slice bounds.1

end Direct300.S3066
