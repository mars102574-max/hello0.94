import Direct300.Schedule

namespace Direct300.S3051

def slice : Slice := ⟨11000422351, 11003860123, 35511464742, 35523109751, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214861 := by decide +kernel

def plan : Schedule 11000422351 11003860123 35511464742 35523109751 :=
  .leaf slice bounds.1

end Direct300.S3051
