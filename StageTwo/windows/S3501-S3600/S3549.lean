import Direct300.Schedule

namespace Direct300.S3549

def slice : Slice := ⟨12706527733, 12709942377, 41310679435, 41322324446, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213416 := by decide +kernel

def plan : Schedule 12706527733 12709942377 41310679435 41322324446 :=
  .leaf slice bounds.1

end Direct300.S3549
