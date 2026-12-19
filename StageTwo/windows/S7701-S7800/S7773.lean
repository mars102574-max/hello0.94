import Direct300.Schedule

namespace Direct300.S7773

def slice : Slice := ⟨26851544707, 26854843852, 90495593067, 90507237016, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206197 := by decide +kernel

def plan : Schedule 26851544707 26854843852 90495593067 90507237016 :=
  .leaf slice bounds.1

end Direct300.S7773
