import Direct300.Schedule

namespace Direct300.S3531

def slice : Slice := ⟨12645056811, 12648472228, 41101069267, 41112714277, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213464 := by decide +kernel

def plan : Schedule 12645056811 12648472228 41101069267 41112714277 :=
  .leaf slice bounds.1

end Direct300.S3531
