import Direct300.Schedule

namespace Direct300.S3184

def slice : Slice := ⟨11457209853, 11460641067, 37060250995, 37071896003, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214451 := by decide +kernel

def plan : Schedule 11457209853 11460641067 37060250995 37071896003 :=
  .leaf slice bounds.1

end Direct300.S3184
