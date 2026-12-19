import Direct300.Schedule

namespace Direct300.S3644

def slice : Slice := ⟨13030729518, 13034140152, 42416955332, 42428600340, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213165 := by decide +kernel

def plan : Schedule 13030729518 13034140152 42416955332 42428600340 :=
  .leaf slice bounds.1

end Direct300.S3644
