import Direct300.Schedule

namespace Direct300.S3473

def slice : Slice := ⟨12446888536, 12450306473, 40425658718, 40437303729, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213622 := by decide +kernel

def plan : Schedule 12446888536 12450306473 40425658718 40437303729 :=
  .leaf slice bounds.1

end Direct300.S3473
