import Direct300.Schedule

namespace Direct300.S3441

def slice : Slice := ⟨12337491348, 12340910694, 40053018418, 40064663427, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213710 := by decide +kernel

def plan : Schedule 12337491348 12340910694 40053018418 40064663427 :=
  .leaf slice bounds.1

end Direct300.S3441
