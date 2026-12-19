import Direct300.Schedule

namespace Direct300.S4108

def slice : Slice := ⟨14608987790, 14612380347, 47820239706, 47831884717, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212035 := by decide +kernel

def plan : Schedule 14608987790 14612380347 47820239706 47831884717 :=
  .leaf slice bounds.1

end Direct300.S4108
