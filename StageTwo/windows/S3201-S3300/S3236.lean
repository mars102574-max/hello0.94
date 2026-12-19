import Direct300.Schedule

namespace Direct300.S3236

def slice : Slice := ⟨11635569473, 11638998204, 37665791486, 37677436496, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214296 := by decide +kernel

def plan : Schedule 11635569473 11638998204 37665791486 37677436496 :=
  .leaf slice bounds.1

end Direct300.S3236
