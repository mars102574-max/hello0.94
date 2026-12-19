import Direct300.Schedule

namespace Direct300.S8150

def slice : Slice := ⟨28094049012, 28097341441, 94885361992, 94897005940, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205777 := by decide +kernel

def plan : Schedule 28094049012 28097341441 94885361992 94897005940 :=
  .leaf slice bounds.1

end Direct300.S8150
