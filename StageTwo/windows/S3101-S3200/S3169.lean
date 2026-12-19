import Direct300.Schedule

namespace Direct300.S3169

def slice : Slice := ⟨11405735849, 11409167787, 36885575855, 36897220862, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214497 := by decide +kernel

def plan : Schedule 11405735849 11409167787 36885575855 36897220862 :=
  .leaf slice bounds.1

end Direct300.S3169
