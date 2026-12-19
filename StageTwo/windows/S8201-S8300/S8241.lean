import Direct300.Schedule

namespace Direct300.S8241

def slice : Slice := ⟨28393589273, 28396880132, 95944961386, 95956605336, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205679 := by decide +kernel

def plan : Schedule 28393589273 28396880132 95944961386 95956605336 :=
  .leaf slice bounds.1

end Direct300.S8241
