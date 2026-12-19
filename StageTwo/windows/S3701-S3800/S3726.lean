import Direct300.Schedule

namespace Direct300.S3726

def slice : Slice := ⟨13310264441, 13313671705, 43371846105, 43383491117, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212954 := by decide +kernel

def plan : Schedule 13310264441 13313671705 43371846105 43383491117 :=
  .leaf slice bounds.1

end Direct300.S3726
