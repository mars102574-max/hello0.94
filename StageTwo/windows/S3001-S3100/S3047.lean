import Direct300.Schedule

namespace Direct300.S3047

def slice : Slice := ⟨10986670757, 10990108731, 35464884705, 35476529713, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214874 := by decide +kernel

def plan : Schedule 10986670757 10990108731 35464884705 35476529713 :=
  .leaf slice bounds.1

end Direct300.S3047
