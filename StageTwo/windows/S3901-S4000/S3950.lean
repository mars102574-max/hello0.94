import Direct300.Schedule

namespace Direct300.S3950

def slice : Slice := ⟨14072498492, 14075896943, 45980328219, 45991973226, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212404 := by decide +kernel

def plan : Schedule 14072498492 14075896943 45980328219 45991973226 :=
  .leaf slice bounds.1

end Direct300.S3950
