import Direct300.Schedule

namespace Direct300.S5081

def slice : Slice := ⟨17893777210, 17897137858, 59150081265, 59161725214, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210041 := by decide +kernel

def plan : Schedule 17893777210 17897137858 59150081265 59161725214 :=
  .leaf slice bounds.1

end Direct300.S5081
