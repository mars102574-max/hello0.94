import Direct300.Schedule

namespace Direct300.S7702

def slice : Slice := ⟨26617258539, 26620558988, 89668872657, 89680516606, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206279 := by decide +kernel

def plan : Schedule 26617258539 26620558988 89668872657 89680516606 :=
  .leaf slice bounds.1

end Direct300.S7702
