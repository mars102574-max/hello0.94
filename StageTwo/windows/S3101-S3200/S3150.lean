import Direct300.Schedule

namespace Direct300.S3150

def slice : Slice := ⟨11340519790, 11343952652, 36664320674, 36675965684, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214554 := by decide +kernel

def plan : Schedule 11340519790 11343952652 36664320674 36675965684 :=
  .leaf slice bounds.1

end Direct300.S3150
