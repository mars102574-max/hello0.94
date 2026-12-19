import Direct300.Schedule

namespace Direct300.S3425

def slice : Slice := ⟨12282775776, 12286195832, 39866698269, 39878343277, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213754 := by decide +kernel

def plan : Schedule 12282775776 12286195832 39866698269 39878343277 :=
  .leaf slice bounds.1

end Direct300.S3425
