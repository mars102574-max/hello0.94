import Direct300.Schedule

namespace Direct300.S3888

def slice : Slice := ⟨13861719622, 13865120458, 45258337632, 45269982644, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212553 := by decide +kernel

def plan : Schedule 13861719622 13865120458 45258337632 45269982644 :=
  .leaf slice bounds.1

end Direct300.S3888
