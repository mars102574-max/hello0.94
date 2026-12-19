import Direct300.Schedule

namespace Direct300.S3514

def slice : Slice := ⟨12586988130, 12590404281, 40903104105, 40914749117, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213510 := by decide +kernel

def plan : Schedule 12586988130 12590404281 40903104105 40914749117 :=
  .leaf slice bounds.1

end Direct300.S3514
