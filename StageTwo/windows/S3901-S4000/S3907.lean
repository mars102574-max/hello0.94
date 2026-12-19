import Direct300.Schedule

namespace Direct300.S3907

def slice : Slice := ⟨13926328871, 13929728971, 45479592812, 45491237821, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212507 := by decide +kernel

def plan : Schedule 13926328871 13929728971 45479592812 45491237821 :=
  .leaf slice bounds.1

end Direct300.S3907
