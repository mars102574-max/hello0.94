import Direct300.Schedule

namespace Direct300.S3168

def slice : Slice := ⟨11402303861, 11405735849, 36873930843, 36885575855, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214500 := by decide +kernel

def plan : Schedule 11402303861 11405735849 36873930843 36885575855 :=
  .leaf slice bounds.1

end Direct300.S3168
