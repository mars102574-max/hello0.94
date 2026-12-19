import Direct300.Schedule

namespace Direct300.S3231

def slice : Slice := ⟨11618425109, 11621854076, 37607566439, 37619211447, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214311 := by decide +kernel

def plan : Schedule 11618425109 11621854076 37607566439 37619211447 :=
  .leaf slice bounds.1

end Direct300.S3231
