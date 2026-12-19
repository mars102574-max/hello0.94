import Direct300.Schedule

namespace Direct300.S3685

def slice : Slice := ⟨13170531533, 13173940472, 42894400719, 42906045730, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213059 := by decide +kernel

def plan : Schedule 13170531533 13173940472 42894400719 42906045730 :=
  .leaf slice bounds.1

end Direct300.S3685
