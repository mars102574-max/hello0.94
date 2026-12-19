import Direct300.Schedule

namespace Direct300.S4145

def slice : Slice := ⟨14734488142, 14737879353, 48251105057, 48262750064, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211951 := by decide +kernel

def plan : Schedule 14734488142 14737879353 48251105057 48262750064 :=
  .leaf slice bounds.1

end Direct300.S4145
