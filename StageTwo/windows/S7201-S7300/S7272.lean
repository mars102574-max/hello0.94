import Direct300.Schedule

namespace Direct300.S7272

def slice : Slice := ⟨25196319130, 25199627768, 84661974412, 84673618363, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206790 := by decide +kernel

def plan : Schedule 25196319130 25199627768 84661974412 84673618363 :=
  .leaf slice bounds.1

end Direct300.S7272
