import Direct300.Schedule

namespace Direct300.S8827

def slice : Slice := ⟨30319164860, 30322446035, 102768315740, 102779959689, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205074 := by decide +kernel

def plan : Schedule 30319164860 30322446035 102768315740 102779959689 :=
  .leaf slice bounds.1

end Direct300.S8827
