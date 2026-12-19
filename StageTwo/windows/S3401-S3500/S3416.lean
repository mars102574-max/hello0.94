import Direct300.Schedule

namespace Direct300.S3416

def slice : Slice := ⟨12251993262, 12255413720, 39761893182, 39773538194, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213779 := by decide +kernel

def plan : Schedule 12251993262 12255413720 39761893182 39773538194 :=
  .leaf slice bounds.1

end Direct300.S3416
