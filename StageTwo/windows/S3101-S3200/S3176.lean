import Direct300.Schedule

namespace Direct300.S3176

def slice : Slice := ⟨11429758404, 11433190004, 36967090921, 36978735930, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214475 := by decide +kernel

def plan : Schedule 11429758404 11433190004 36967090921 36978735930 :=
  .leaf slice bounds.1

end Direct300.S3176
