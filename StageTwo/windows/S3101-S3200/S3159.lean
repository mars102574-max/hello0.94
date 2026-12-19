import Direct300.Schedule

namespace Direct300.S3159

def slice : Slice := ⟨11371413794, 11374846218, 36769125759, 36780770769, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214527 := by decide +kernel

def plan : Schedule 11371413794 11374846218 36769125759 36780770769 :=
  .leaf slice bounds.1

end Direct300.S3159
