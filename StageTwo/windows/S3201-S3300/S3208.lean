import Direct300.Schedule

namespace Direct300.S3208

def slice : Slice := ⟨11539545731, 11542975793, 37339731223, 37351376231, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214379 := by decide +kernel

def plan : Schedule 11539545731 11542975793 37339731223 37351376231 :=
  .leaf slice bounds.1

end Direct300.S3208
