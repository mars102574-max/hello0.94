import Direct300.Schedule

namespace Direct300.S3417

def slice : Slice := ⟨12255413720, 12258834133, 39773538194, 39785183203, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213776 := by decide +kernel

def plan : Schedule 12255413720 12258834133 39773538194 39785183203 :=
  .leaf slice bounds.1

end Direct300.S3417
