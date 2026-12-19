import Direct300.Schedule

namespace Direct300.S7680

def slice : Slice := ⟨26544643982, 26547944838, 89412705772, 89424349721, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206304 := by decide +kernel

def plan : Schedule 26544643982 26547944838 89412705772 89424349721 :=
  .leaf slice bounds.1

end Direct300.S7680
