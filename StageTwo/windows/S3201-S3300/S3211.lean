import Direct300.Schedule

namespace Direct300.S3211

def slice : Slice := ⟨11549835775, 11553265694, 37374666250, 37386311259, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214370 := by decide +kernel

def plan : Schedule 11549835775 11553265694 37374666250 37386311259 :=
  .leaf slice bounds.1

end Direct300.S3211
