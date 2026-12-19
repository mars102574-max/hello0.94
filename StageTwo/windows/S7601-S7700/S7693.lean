import Direct300.Schedule

namespace Direct300.S7693

def slice : Slice := ⟨26587553665, 26590854281, 89564077112, 89575721063, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206289 := by decide +kernel

def plan : Schedule 26587553665 26590854281 89564077112 89575721063 :=
  .leaf slice bounds.1

end Direct300.S7693
