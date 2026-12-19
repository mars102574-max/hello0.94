import Direct300.Schedule

namespace Direct300.S2032

def slice : Slice := ⟨7467221218, 7470722713, 23645200133, 23656845143, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218844 := by decide +kernel

def plan : Schedule 7467221218 7470722713 23645200133 23656845143 :=
  .leaf slice bounds.1

end Direct300.S2032
