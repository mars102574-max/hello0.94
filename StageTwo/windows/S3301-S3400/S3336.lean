import Direct300.Schedule

namespace Direct300.S3336

def slice : Slice := ⟨11978210784, 11981634859, 38830292428, 38841937440, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214005 := by decide +kernel

def plan : Schedule 11978210784 11981634859 38830292428 38841937440 :=
  .leaf slice bounds.1

end Direct300.S3336
