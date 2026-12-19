import Direct300.Schedule

namespace Direct300.S3605

def slice : Slice := ⟨12897682210, 12901094476, 41962799965, 41974444974, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213267 := by decide +kernel

def plan : Schedule 12897682210 12901094476 41962799965 41974444974 :=
  .leaf slice bounds.1

end Direct300.S3605
