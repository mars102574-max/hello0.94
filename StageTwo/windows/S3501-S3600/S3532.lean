import Direct300.Schedule

namespace Direct300.S3532

def slice : Slice := ⟨12648472228, 12651887601, 41112714277, 41124359285, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213461 := by decide +kernel

def plan : Schedule 12648472228 12651887601 41112714277 41124359285 :=
  .leaf slice bounds.1

end Direct300.S3532
