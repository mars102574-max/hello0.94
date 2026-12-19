import Direct300.Schedule

namespace Direct300.S3952

def slice : Slice := ⟨14079295357, 14082693732, 46003618238, 46015263246, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212399 := by decide +kernel

def plan : Schedule 14079295357 14082693732 46003618238 46015263246 :=
  .leaf slice bounds.1

end Direct300.S3952
