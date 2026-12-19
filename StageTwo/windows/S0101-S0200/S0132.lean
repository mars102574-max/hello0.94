import Direct300.Schedule

namespace Direct300.S0132

def slice : Slice := ⟨554585521, 558585082, 1526619067, 1538267582, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 249973 := by decide +kernel

def plan : Schedule 554585521 558585082 1526619067 1538267582 :=
  .leaf slice bounds.1

end Direct300.S0132
