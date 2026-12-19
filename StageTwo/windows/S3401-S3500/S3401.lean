import Direct300.Schedule

namespace Direct300.S3401

def slice : Slice := ⟨12200681032, 12204102161, 39587218042, 39598863051, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213821 := by decide +kernel

def plan : Schedule 12200681032 12204102161 39587218042 39598863051 :=
  .leaf slice bounds.1

end Direct300.S3401
