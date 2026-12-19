import Direct300.Schedule

namespace Direct300.S6145

def slice : Slice := ⟨21454233955, 21457566824, 71539243432, 71550887383, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208305 := by decide +kernel

def plan : Schedule 21454233955 21457566824 71539243432 71550887383 :=
  .leaf slice bounds.1

end Direct300.S6145
