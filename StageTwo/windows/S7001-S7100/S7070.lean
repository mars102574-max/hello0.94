import Direct300.Schedule

namespace Direct300.S7070

def slice : Slice := ⟨24527567455, 24530880122, 82309896632, 82321540581, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207042 := by decide +kernel

def plan : Schedule 24527567455 24530880122 82309896632 82321540581 :=
  .leaf slice bounds.1

end Direct300.S7070
