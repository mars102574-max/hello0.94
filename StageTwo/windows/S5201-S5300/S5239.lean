import Direct300.Schedule

namespace Direct300.S5239

def slice : Slice := ⟨18424404010, 18427760153, 60989825272, 61001469221, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209759 := by decide +kernel

def plan : Schedule 18424404010 18427760153 60989825272 61001469221 :=
  .leaf slice bounds.1

end Direct300.S5239
