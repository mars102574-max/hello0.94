import Direct300.Schedule

namespace Direct300.S3932

def slice : Slice := ⟨14011319834, 14014718973, 45770718048, 45782363056, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212447 := by decide +kernel

def plan : Schedule 14011319834 14014718973 45770718048 45782363056 :=
  .leaf slice bounds.1

end Direct300.S3932
