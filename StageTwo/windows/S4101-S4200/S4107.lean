import Direct300.Schedule

namespace Direct300.S4107

def slice : Slice := ⟨14605595197, 14608987790, 47808594698, 47820239706, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212038 := by decide +kernel

def plan : Schedule 14605595197 14608987790 47808594698 47820239706 :=
  .leaf slice bounds.1

end Direct300.S4107
