import Direct300.Schedule

namespace Direct300.S8255

def slice : Slice := ⟨28439659738, 28442950357, 96107976680, 96119620629, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205664 := by decide +kernel

def plan : Schedule 28439659738 28442950357 96107976680 96119620629 :=
  .leaf slice bounds.1

end Direct300.S8255
