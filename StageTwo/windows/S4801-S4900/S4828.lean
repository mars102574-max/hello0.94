import Direct300.Schedule

namespace Direct300.S4828

def slice : Slice := ⟨17042584511, 17045952699, 56204162067, 56215806016, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210512 := by decide +kernel

def plan : Schedule 17042584511 17045952699 56204162067 56215806016 :=
  .leaf slice bounds.1

end Direct300.S4828
