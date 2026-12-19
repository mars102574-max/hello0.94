import Direct300.Schedule

namespace Direct300.S3119

def slice : Slice := ⟨11234076804, 11237511185, 36303325384, 36314970392, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214649 := by decide +kernel

def plan : Schedule 11234076804 11237511185 36303325384 36314970392 :=
  .leaf slice bounds.1

end Direct300.S3119
