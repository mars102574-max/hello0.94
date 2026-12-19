import Direct300.Schedule

namespace Direct300.S3654

def slice : Slice := ⟨13064833988, 13068244207, 42533405426, 42545050436, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213139 := by decide +kernel

def plan : Schedule 13064833988 13068244207 42533405426 42545050436 :=
  .leaf slice bounds.1

end Direct300.S3654
