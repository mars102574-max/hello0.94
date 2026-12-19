import Direct300.Schedule

namespace Direct300.S5093

def slice : Slice := ⟨17934103075, 17937463375, 59289808659, 59301452606, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210019 := by decide +kernel

def plan : Schedule 17934103075 17937463375 59289808659 59301452606 :=
  .leaf slice bounds.1

end Direct300.S5093
