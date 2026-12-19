import Direct300.Schedule

namespace Direct300.S3273

def slice : Slice := ⟨11762401110, 11765828100, 38096656834, 38108301844, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214187 := by decide +kernel

def plan : Schedule 11762401110 11765828100 38096656834 38108301844 :=
  .leaf slice bounds.1

end Direct300.S3273
