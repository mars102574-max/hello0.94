import Direct300.Schedule

namespace Direct300.S3931

def slice : Slice := ⟨14007920656, 14011319834, 45759073037, 45770718048, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212449 := by decide +kernel

def plan : Schedule 14007920656 14011319834 45759073037 45770718048 :=
  .leaf slice bounds.1

end Direct300.S3931
