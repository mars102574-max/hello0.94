import Direct300.Schedule

namespace Direct300.S3439

def slice : Slice := ⟨12330652523, 12334071958, 40029728401, 40041373410, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213715 := by decide +kernel

def plan : Schedule 12330652523 12334071958 40029728401 40041373410 :=
  .leaf slice bounds.1

end Direct300.S3439
