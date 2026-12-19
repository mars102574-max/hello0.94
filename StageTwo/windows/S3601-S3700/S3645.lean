import Direct300.Schedule

namespace Direct300.S3645

def slice : Slice := ⟨13034140152, 13037550745, 42428600340, 42440245352, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213163 := by decide +kernel

def plan : Schedule 13034140152 13037550745 42428600340 42440245352 :=
  .leaf slice bounds.1

end Direct300.S3645
