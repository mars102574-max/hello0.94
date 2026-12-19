import Direct300.Schedule

namespace Direct300.S3170

def slice : Slice := ⟨11409167787, 11412599678, 36897220862, 36908865874, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214494 := by decide +kernel

def plan : Schedule 11409167787 11412599678 36897220862 36908865874 :=
  .leaf slice bounds.1

end Direct300.S3170
