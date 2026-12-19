import Direct300.Schedule

namespace Direct300.S7570

def slice : Slice := ⟨26181436183, 26184739092, 88131871336, 88143515286, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206432 := by decide +kernel

def plan : Schedule 26181436183 26184739092 88131871336 88143515286 :=
  .leaf slice bounds.1

end Direct300.S7570
