import Direct300.Schedule

namespace Direct300.S1445

def slice : Slice := ⟨5396599652, 5400156408, 16809579598, 16821224609, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222298 := by decide +kernel

def plan : Schedule 5396599652 5400156408 16809579598 16821224609 :=
  .leaf slice bounds.1

end Direct300.S1445
