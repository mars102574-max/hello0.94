import Direct300.Schedule

namespace Direct300.S3921

def slice : Slice := ⟨13973926770, 13977326331, 45642622945, 45654267953, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212473 := by decide +kernel

def plan : Schedule 13973926770 13977326331 45642622945 45654267953 :=
  .leaf slice bounds.1

end Direct300.S3921
