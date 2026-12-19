import Direct300.Schedule

namespace Direct300.S3472

def slice : Slice := ⟨12443470556, 12446888536, 40414013709, 40425658718, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213624 := by decide +kernel

def plan : Schedule 12443470556 12446888536 40414013709 40425658718 :=
  .leaf slice bounds.1

end Direct300.S3472
