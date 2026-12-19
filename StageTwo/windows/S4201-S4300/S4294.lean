import Direct300.Schedule

namespace Direct300.S4294

def slice : Slice := ⟨15239384970, 15242770895, 49986211461, 49997856470, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211621 := by decide +kernel

def plan : Schedule 15239384970 15242770895 49986211461 49997856470 :=
  .leaf slice bounds.1

end Direct300.S4294
