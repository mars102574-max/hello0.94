import Direct300.Schedule

namespace Direct300.S5649

def slice : Slice := ⟨19798135508, 19801480617, 65763844529, 65775488477, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209070 := by decide +kernel

def plan : Schedule 19798135508 19801480617 65763844529 65775488477 :=
  .leaf slice bounds.1

end Direct300.S5649
