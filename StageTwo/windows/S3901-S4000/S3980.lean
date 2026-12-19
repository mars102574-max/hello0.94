import Direct300.Schedule

namespace Direct300.S3980

def slice : Slice := ⟨14174435504, 14177832817, 46329678499, 46341323509, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212333 := by decide +kernel

def plan : Schedule 14174435504 14177832817 46329678499 46341323509 :=
  .leaf slice bounds.1

end Direct300.S3980
