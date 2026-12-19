import Direct300.Schedule

namespace Direct300.S1415

def slice : Slice := ⟨5289843604, 5293403816, 16460229317, 16471874326, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222514 := by decide +kernel

def plan : Schedule 5289843604 5293403816 16460229317 16471874326 :=
  .leaf slice bounds.1

end Direct300.S1415
