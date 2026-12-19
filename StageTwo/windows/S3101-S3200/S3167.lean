import Direct300.Schedule

namespace Direct300.S3167

def slice : Slice := ⟨11398871826, 11402303861, 36862285836, 36873930843, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214503 := by decide +kernel

def plan : Schedule 11398871826 11402303861 36862285836 36873930843 :=
  .leaf slice bounds.1

end Direct300.S3167
