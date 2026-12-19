import Direct300.Schedule

namespace Direct300.S3638

def slice : Slice := ⟨13010264840, 13013675724, 42347085276, 42358730286, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213181 := by decide +kernel

def plan : Schedule 13010264840 13013675724 42347085276 42358730286 :=
  .leaf slice bounds.1

end Direct300.S3638
