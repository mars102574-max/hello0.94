import Direct300.Schedule

namespace Direct300.S5895

def slice : Slice := ⟨20620265709, 20623604608, 68628256080, 68639900032, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208682 := by decide +kernel

def plan : Schedule 20620265709 20623604608 68628256080 68639900032 :=
  .leaf slice bounds.1

end Direct300.S5895
