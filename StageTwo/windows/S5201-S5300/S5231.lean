import Direct300.Schedule

namespace Direct300.S5231

def slice : Slice := ⟨18397553853, 18400910221, 60896673677, 60908317626, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209773 := by decide +kernel

def plan : Schedule 18397553853 18400910221 60896673677 60908317626 :=
  .leaf slice bounds.1

end Direct300.S5231
