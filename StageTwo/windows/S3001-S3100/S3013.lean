import Direct300.Schedule

namespace Direct300.S3013

def slice : Slice := ⟨10869749435, 10873189138, 35068954383, 35080599392, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214982 := by decide +kernel

def plan : Schedule 10869749435 10873189138 35068954383 35080599392 :=
  .leaf slice bounds.1

end Direct300.S3013
