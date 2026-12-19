import Direct300.Schedule

namespace Direct300.S9045

def slice : Slice := ⟨31034087671, 31037365420, 105306696709, 105318340658, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204860 := by decide +kernel

def plan : Schedule 31034087671 31037365420 105306696709 105318340658 :=
  .leaf slice bounds.1

end Direct300.S9045
