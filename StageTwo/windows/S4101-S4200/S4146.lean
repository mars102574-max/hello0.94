import Direct300.Schedule

namespace Direct300.S4146

def slice : Slice := ⟨14737879353, 14741270529, 48262750064, 48274395075, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211949 := by decide +kernel

def plan : Schedule 14737879353 14741270529 48262750064 48274395075 :=
  .leaf slice bounds.1

end Direct300.S4146
