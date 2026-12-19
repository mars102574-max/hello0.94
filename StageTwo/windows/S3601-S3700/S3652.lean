import Direct300.Schedule

namespace Direct300.S3652

def slice : Slice := ⟨13058013426, 13061423728, 42510115407, 42521760417, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213144 := by decide +kernel

def plan : Schedule 13058013426 13061423728 42510115407 42521760417 :=
  .leaf slice bounds.1

end Direct300.S3652
