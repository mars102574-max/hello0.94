import Direct300.Schedule

namespace Direct300.S3050

def slice : Slice := ⟨10996984528, 11000422351, 35499819732, 35511464742, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214864 := by decide +kernel

def plan : Schedule 10996984528 11000422351 35499819732 35511464742 :=
  .leaf slice bounds.1

end Direct300.S3050
