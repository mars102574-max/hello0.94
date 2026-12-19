import Direct300.Schedule

namespace Direct300.S3440

def slice : Slice := ⟨12334071958, 12337491348, 40041373410, 40053018418, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213712 := by decide +kernel

def plan : Schedule 12334071958 12337491348 40041373410 40053018418 :=
  .leaf slice bounds.1

end Direct300.S3440
