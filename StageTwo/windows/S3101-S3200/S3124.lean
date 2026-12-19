import Direct300.Schedule

namespace Direct300.S3124

def slice : Slice := ⟨11251248217, 11254682352, 36361550428, 36373195438, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214634 := by decide +kernel

def plan : Schedule 11251248217 11254682352 36361550428 36373195438 :=
  .leaf slice bounds.1

end Direct300.S3124
