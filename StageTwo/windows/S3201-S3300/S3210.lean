import Direct300.Schedule

namespace Direct300.S3210

def slice : Slice := ⟨11546405808, 11549835775, 37363021241, 37374666250, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214373 := by decide +kernel

def plan : Schedule 11546405808 11549835775 37363021241 37374666250 :=
  .leaf slice bounds.1

end Direct300.S3210
