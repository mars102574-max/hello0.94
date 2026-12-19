import Direct300.Schedule

namespace Direct300.S4375

def slice : Slice := ⟨15513531646, 15516914472, 50929452985, 50941096934, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211427 := by decide +kernel

def plan : Schedule 15513531646 15516914472 50929452985 50941096934 :=
  .leaf slice bounds.1

end Direct300.S4375
