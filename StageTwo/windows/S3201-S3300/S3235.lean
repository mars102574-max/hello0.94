import Direct300.Schedule

namespace Direct300.S3235

def slice : Slice := ⟨11632140695, 11635569473, 37654146476, 37665791486, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214299 := by decide +kernel

def plan : Schedule 11632140695 11635569473 37654146476 37665791486 :=
  .leaf slice bounds.1

end Direct300.S3235
