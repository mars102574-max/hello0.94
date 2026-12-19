import Direct300.Schedule

namespace Direct300.S3007

def slice : Slice := ⟨10849110140, 10852550151, 34999084325, 35010729336, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215001 := by decide +kernel

def plan : Schedule 10849110140 10852550151 34999084325 35010729336 :=
  .leaf slice bounds.1

end Direct300.S3007
