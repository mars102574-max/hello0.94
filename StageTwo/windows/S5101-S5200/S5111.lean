import Direct300.Schedule

namespace Direct300.S5111

def slice : Slice := ⟨17994584067, 17997943848, 59499399746, 59511043696, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209987 := by decide +kernel

def plan : Schedule 17994584067 17997943848 59499399746 59511043696 :=
  .leaf slice bounds.1

end Direct300.S5111
