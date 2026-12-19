import Direct300.Schedule

namespace Direct300.S3919

def slice : Slice := ⟨13967127532, 13970527170, 45619332926, 45630977934, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212478 := by decide +kernel

def plan : Schedule 13967127532 13970527170 45619332926 45630977934 :=
  .leaf slice bounds.1

end Direct300.S3919
