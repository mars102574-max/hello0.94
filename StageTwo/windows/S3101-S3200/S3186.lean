import Direct300.Schedule

namespace Direct300.S3186

def slice : Slice := ⟨11464072233, 11467503351, 37083541013, 37095186023, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214445 := by decide +kernel

def plan : Schedule 11464072233 11467503351 37083541013 37095186023 :=
  .leaf slice bounds.1

end Direct300.S3186
