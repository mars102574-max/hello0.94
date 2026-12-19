import Direct300.Schedule

namespace Direct300.S5270

def slice : Slice := ⟨18528431441, 18531786718, 61350787704, 61362431653, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209705 := by decide +kernel

def plan : Schedule 18528431441 18531786718 61350787704 61362431653 :=
  .leaf slice bounds.1

end Direct300.S5270
