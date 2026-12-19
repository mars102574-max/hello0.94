import Direct300.Schedule

namespace Direct300.S3142

def slice : Slice := ⟨11313055138, 11316488390, 36571160598, 36582805607, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214579 := by decide +kernel

def plan : Schedule 11313055138 11316488390 36571160598 36582805607 :=
  .leaf slice bounds.1

end Direct300.S3142
