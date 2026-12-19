import Direct300.Schedule

namespace Direct300.S3533

def slice : Slice := ⟨12651887601, 12655302932, 41124359285, 41136004296, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213459 := by decide +kernel

def plan : Schedule 12651887601 12655302932 41124359285 41136004296 :=
  .leaf slice bounds.1

end Direct300.S3533
