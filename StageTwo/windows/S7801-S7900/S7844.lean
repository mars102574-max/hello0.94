import Direct300.Schedule

namespace Direct300.S7844

def slice : Slice := ⟨27085738727, 27089036581, 91322313473, 91333957424, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206116 := by decide +kernel

def plan : Schedule 27085738727 27089036581 91322313473 91333957424 :=
  .leaf slice bounds.1

end Direct300.S7844
