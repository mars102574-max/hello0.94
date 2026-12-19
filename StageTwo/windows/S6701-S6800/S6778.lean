import Direct300.Schedule

namespace Direct300.S6778

def slice : Slice := ⟨23559388905, 23562707623, 78909863406, 78921507355, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207420 := by decide +kernel

def plan : Schedule 23559388905 23562707623 78909863406 78921507355 :=
  .leaf slice bounds.1

end Direct300.S6778
