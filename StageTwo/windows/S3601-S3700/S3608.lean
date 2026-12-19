import Direct300.Schedule

namespace Direct300.S3608

def slice : Slice := ⟨12907918882, 12911331022, 41997734992, 42009380001, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213259 := by decide +kernel

def plan : Schedule 12907918882 12911331022 41997734992 42009380001 :=
  .leaf slice bounds.1

end Direct300.S3608
