import Direct300.Schedule

namespace Direct300.S3012

def slice : Slice := ⟨10866309681, 10869749435, 35057309375, 35068954383, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214985 := by decide +kernel

def plan : Schedule 10866309681 10869749435 35057309375 35068954383 :=
  .leaf slice bounds.1

end Direct300.S3012
