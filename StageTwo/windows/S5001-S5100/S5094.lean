import Direct300.Schedule

namespace Direct300.S5094

def slice : Slice := ⟨17937463375, 17940823647, 59301452606, 59313096557, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210017 := by decide +kernel

def plan : Schedule 17937463375 17940823647 59301452606 59313096557 :=
  .leaf slice bounds.1

end Direct300.S5094
