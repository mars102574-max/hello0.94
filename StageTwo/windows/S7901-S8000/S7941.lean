import Direct300.Schedule

namespace Direct300.S7941

def slice : Slice := ⟨27405546633, 27408842743, 92451776565, 92463420515, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206007 := by decide +kernel

def plan : Schedule 27405546633 27408842743 92451776565 92463420515 :=
  .leaf slice bounds.1

end Direct300.S7941
