import Direct300.Schedule

namespace Direct300.S3424

def slice : Slice := ⟨12279355674, 12282775776, 39855053256, 39866698269, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 213757 := by decide +kernel

def plan : Schedule 12279355674 12282775776 39855053256 39866698269 :=
  .leaf slice bounds.1

end Direct300.S3424
