import Direct300.Schedule

namespace Direct300.S3691

def slice : Slice := ⟨13190984548, 13194393240, 42964270776, 42975915784, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213044 := by decide +kernel

def plan : Schedule 13190984548 13194393240 42964270776 42975915784 :=
  .leaf slice bounds.1

end Direct300.S3691
