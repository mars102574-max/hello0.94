import Direct300.Schedule

namespace Direct300.S3598

def slice : Slice := ⟨12873795167, 12877207728, 41881284899, 41892929908, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213286 := by decide +kernel

def plan : Schedule 12873795167 12877207728 41881284899 41892929908 :=
  .leaf slice bounds.1

end Direct300.S3598
