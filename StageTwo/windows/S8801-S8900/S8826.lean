import Direct300.Schedule

namespace Direct300.S8826

def slice : Slice := ⟨30315883669, 30319164860, 102756671791, 102768315740, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205075 := by decide +kernel

def plan : Schedule 30315883669 30319164860 102756671791 102768315740 :=
  .leaf slice bounds.1

end Direct300.S8826
