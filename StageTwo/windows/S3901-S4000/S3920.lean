import Direct300.Schedule

namespace Direct300.S3920

def slice : Slice := ⟨13970527170, 13973926770, 45630977934, 45642622945, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212475 := by decide +kernel

def plan : Schedule 13970527170 13973926770 45630977934 45642622945 :=
  .leaf slice bounds.1

end Direct300.S3920
