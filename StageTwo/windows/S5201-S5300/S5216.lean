import Direct300.Schedule

namespace Direct300.S5216

def slice : Slice := ⟨18347204961, 18350561751, 60722014436, 60733658385, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209800 := by decide +kernel

def plan : Schedule 18347204961 18350561751 60722014436 60733658385 :=
  .leaf slice bounds.1

end Direct300.S5216
