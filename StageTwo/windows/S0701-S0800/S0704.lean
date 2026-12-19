import Direct300.Schedule

namespace Direct300.S0704

def slice : Slice := ⟨2723548582, 2727223453, 8187017118, 8198649089, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229680 := by decide +kernel

def plan : Schedule 2723548582 2727223453 8187017118 8198649089 :=
  .leaf slice bounds.1

end Direct300.S0704
