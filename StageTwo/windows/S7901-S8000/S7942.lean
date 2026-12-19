import Direct300.Schedule

namespace Direct300.S7942

def slice : Slice := ⟨27408842743, 27412138835, 92463420515, 92475064465, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206006 := by decide +kernel

def plan : Schedule 27408842743 27412138835 92463420515 92475064465 :=
  .leaf slice bounds.1

end Direct300.S7942
