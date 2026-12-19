import Direct300.Schedule

namespace Direct300.S3446

def slice : Slice := ⟨12354587637, 12358006762, 40111243467, 40122888476, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213696 := by decide +kernel

def plan : Schedule 12354587637 12358006762 40111243467 40122888476 :=
  .leaf slice bounds.1

end Direct300.S3446
