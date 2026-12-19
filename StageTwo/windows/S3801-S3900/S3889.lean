import Direct300.Schedule

namespace Direct300.S3889

def slice : Slice := ⟨13865120458, 13868521254, 45269982644, 45281627652, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212550 := by decide +kernel

def plan : Schedule 13865120458 13868521254 45269982644 45281627652 :=
  .leaf slice bounds.1

end Direct300.S3889
