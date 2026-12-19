import Direct300.Schedule

namespace Direct300.S3171

def slice : Slice := ⟨11412599678, 11416031520, 36908865874, 36920510883, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214491 := by decide +kernel

def plan : Schedule 11412599678 11416031520 36908865874 36920510883 :=
  .leaf slice bounds.1

end Direct300.S3171
