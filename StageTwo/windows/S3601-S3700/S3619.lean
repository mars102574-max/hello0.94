import Direct300.Schedule

namespace Direct300.S3619

def slice : Slice := ⟨12945450111, 12948861789, 42125830096, 42137475105, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213230 := by decide +kernel

def plan : Schedule 12945450111 12948861789 42125830096 42137475105 :=
  .leaf slice bounds.1

end Direct300.S3619
