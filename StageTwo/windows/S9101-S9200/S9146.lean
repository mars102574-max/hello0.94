import Direct300.Schedule

namespace Direct300.S9146

def slice : Slice := ⟨31365062331, 31368338523, 106482735600, 106494379549, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204762 := by decide +kernel

def plan : Schedule 31365062331 31368338523 106482735600 106494379549 :=
  .leaf slice bounds.1

end Direct300.S9146
