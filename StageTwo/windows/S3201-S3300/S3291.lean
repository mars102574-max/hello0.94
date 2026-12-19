import Direct300.Schedule

namespace Direct300.S3291

def slice : Slice := ⟨11824079789, 11827505940, 38306267004, 38317912014, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214135 := by decide +kernel

def plan : Schedule 11824079789 11827505940 38306267004 38317912014 :=
  .leaf slice bounds.1

end Direct300.S3291
