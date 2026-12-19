import Direct300.Schedule

namespace Direct300.S3299

def slice : Slice := ⟨11851487695, 11854913475, 38399427079, 38411072091, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214112 := by decide +kernel

def plan : Schedule 11851487695 11854913475 38399427079 38411072091 :=
  .leaf slice bounds.1

end Direct300.S3299
