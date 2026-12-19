import Direct300.Schedule

namespace Direct300.S3177

def slice : Slice := ⟨11433190004, 11436621556, 36978735930, 36990380940, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214472 := by decide +kernel

def plan : Schedule 11433190004 11436621556 36978735930 36990380940 :=
  .leaf slice bounds.1

end Direct300.S3177
