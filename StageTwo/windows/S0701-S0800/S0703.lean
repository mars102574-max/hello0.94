import Direct300.Schedule

namespace Direct300.S0703

def slice : Slice := ⟨2719873463, 2723548582, 8175385151, 8187017118, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 229695 := by decide +kernel

def plan : Schedule 2719873463 2723548582 8175385151 8187017118 :=
  .leaf slice bounds.1

end Direct300.S0703
