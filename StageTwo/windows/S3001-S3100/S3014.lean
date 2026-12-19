import Direct300.Schedule

namespace Direct300.S3014

def slice : Slice := ⟨10873189138, 10876628790, 35080599392, 35092244401, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214979 := by decide +kernel

def plan : Schedule 10873189138 10876628790 35080599392 35092244401 :=
  .leaf slice bounds.1

end Direct300.S3014
