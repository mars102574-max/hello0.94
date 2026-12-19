import Direct300.Schedule

namespace Direct300.S5648

def slice : Slice := ⟨19794790373, 19798135508, 65752200580, 65763844529, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209071 := by decide +kernel

def plan : Schedule 19794790373 19798135508 65752200580 65763844529 :=
  .leaf slice bounds.1

end Direct300.S5648
