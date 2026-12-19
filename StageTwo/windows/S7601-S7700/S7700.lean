import Direct300.Schedule

namespace Direct300.S7700

def slice : Slice := ⟨26610657585, 26613958071, 89645584758, 89657228707, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206281 := by decide +kernel

def plan : Schedule 26610657585 26613958071 89645584758 89657228707 :=
  .leaf slice bounds.1

end Direct300.S7700
