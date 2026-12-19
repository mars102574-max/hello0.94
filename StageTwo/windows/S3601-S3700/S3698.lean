import Direct300.Schedule

namespace Direct300.S3698

def slice : Slice := ⟨13214844532, 13218252937, 43045785842, 43057430851, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213026 := by decide +kernel

def plan : Schedule 13214844532 13218252937 43045785842 43057430851 :=
  .leaf slice bounds.1

end Direct300.S3698
