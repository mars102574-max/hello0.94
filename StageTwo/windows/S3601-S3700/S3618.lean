import Direct300.Schedule

namespace Direct300.S3618

def slice : Slice := ⟨12942038391, 12945450111, 42114185088, 42125830096, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213233 := by decide +kernel

def plan : Schedule 12942038391 12945450111 42114185088 42125830096 :=
  .leaf slice bounds.1

end Direct300.S3618
