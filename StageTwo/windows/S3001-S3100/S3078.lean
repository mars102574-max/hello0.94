import Direct300.Schedule

namespace Direct300.S3078

def slice : Slice := ⟨11093224542, 11096660958, 35825879997, 35837525006, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214776 := by decide +kernel

def plan : Schedule 11093224542 11096660958 35825879997 35837525006 :=
  .leaf slice bounds.1

end Direct300.S3078
