import Direct300.Schedule

namespace Direct300.S3166

def slice : Slice := ⟨11395439742, 11398871826, 36850640827, 36862285836, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214506 := by decide +kernel

def plan : Schedule 11395439742 11398871826 36850640827 36862285836 :=
  .leaf slice bounds.1

end Direct300.S3166
