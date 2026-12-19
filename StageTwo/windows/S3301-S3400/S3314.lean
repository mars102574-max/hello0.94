import Direct300.Schedule

namespace Direct300.S3314

def slice : Slice := ⟨11902869527, 11906294613, 38574102221, 38585747230, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214068 := by decide +kernel

def plan : Schedule 11902869527 11906294613 38574102221 38585747230 :=
  .leaf slice bounds.1

end Direct300.S3314
