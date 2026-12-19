import Direct300.Schedule

namespace Direct300.S6239

def slice : Slice := ⟨21767421072, 21770751742, 72633774677, 72645418627, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208167 := by decide +kernel

def plan : Schedule 21767421072 21770751742 72633774677 72645418627 :=
  .leaf slice bounds.1

end Direct300.S6239
