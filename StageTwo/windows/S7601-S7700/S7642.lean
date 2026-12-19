import Direct300.Schedule

namespace Direct300.S7642

def slice : Slice := ⟨26419197709, 26422499271, 88970235692, 88981879644, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206348 := by decide +kernel

def plan : Schedule 26419197709 26422499271 88970235692 88981879644 :=
  .leaf slice bounds.1

end Direct300.S7642
