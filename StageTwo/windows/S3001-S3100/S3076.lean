import Direct300.Schedule

namespace Direct300.S3076

def slice : Slice := ⟨11086351559, 11089788076, 35802589976, 35814234988, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214783 := by decide +kernel

def plan : Schedule 11086351559 11089788076 35802589976 35814234988 :=
  .leaf slice bounds.1

end Direct300.S3076
