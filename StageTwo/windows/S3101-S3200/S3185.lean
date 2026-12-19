import Direct300.Schedule

namespace Direct300.S3185

def slice : Slice := ⟨11460641067, 11464072233, 37071896003, 37083541013, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214448 := by decide +kernel

def plan : Schedule 11460641067 11464072233 37071896003 37083541013 :=
  .leaf slice bounds.1

end Direct300.S3185
