import Direct300.Schedule

namespace Direct300.S3300

def slice : Slice := ⟨11854913475, 11858339208, 38411072091, 38422717100, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214109 := by decide +kernel

def plan : Schedule 11854913475 11858339208 38411072091 38422717100 :=
  .leaf slice bounds.1

end Direct300.S3300
