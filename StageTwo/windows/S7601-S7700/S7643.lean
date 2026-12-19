import Direct300.Schedule

namespace Direct300.S7643

def slice : Slice := ⟨26422499271, 26425800813, 88981879644, 88993523591, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206347 := by decide +kernel

def plan : Schedule 26422499271 26425800813 88981879644 88993523591 :=
  .leaf slice bounds.1

end Direct300.S7643
