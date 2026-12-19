import Direct300.Schedule

namespace Direct300.S3647

def slice : Slice := ⟨13040961296, 13044371805, 42451890362, 42463535370, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213157 := by decide +kernel

def plan : Schedule 13040961296 13044371805 42451890362 42463535370 :=
  .leaf slice bounds.1

end Direct300.S3647
