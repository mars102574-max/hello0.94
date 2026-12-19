import Direct300.Schedule

namespace Direct300.S5325

def slice : Slice := ⟨18712930443, 18716284196, 61991204921, 62002848870, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209610 := by decide +kernel

def plan : Schedule 18712930443 18716284196 61991204921 62002848870 :=
  .leaf slice bounds.1

end Direct300.S5325
