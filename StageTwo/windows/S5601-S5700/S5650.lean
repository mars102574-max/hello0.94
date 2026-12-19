import Direct300.Schedule

namespace Direct300.S5650

def slice : Slice := ⟨19801480617, 19804825701, 65775488477, 65787132426, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209068 := by decide +kernel

def plan : Schedule 19801480617 19804825701 65775488477 65787132426 :=
  .leaf slice bounds.1

end Direct300.S5650
