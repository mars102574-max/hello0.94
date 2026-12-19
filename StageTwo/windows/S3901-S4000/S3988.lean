import Direct300.Schedule

namespace Direct300.S3988

def slice : Slice := ⟨14201612949, 14205009960, 46422838575, 46434483585, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212314 := by decide +kernel

def plan : Schedule 14201612949 14205009960 46422838575 46434483585 :=
  .leaf slice bounds.1

end Direct300.S3988
