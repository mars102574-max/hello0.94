import Direct300.Schedule

namespace Direct300.S3146

def slice : Slice := ⟨11326787855, 11330220912, 36617740638, 36629385648, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214567 := by decide +kernel

def plan : Schedule 11326787855 11330220912 36617740638 36629385648 :=
  .leaf slice bounds.1

end Direct300.S3146
