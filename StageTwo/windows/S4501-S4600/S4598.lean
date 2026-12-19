import Direct300.Schedule

namespace Direct300.S4598

def slice : Slice := ⟨16267072841, 16270448266, 53526053701, 53537697653, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210965 := by decide +kernel

def plan : Schedule 16267072841 16270448266 53526053701 53537697653 :=
  .leaf slice bounds.1

end Direct300.S4598
