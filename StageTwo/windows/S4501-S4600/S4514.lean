import Direct300.Schedule

namespace Direct300.S4514

def slice : Slice := ⟨15983421073, 15986799239, 52547961951, 52559605902, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211136 := by decide +kernel

def plan : Schedule 15983421073 15986799239 52547961951 52559605902 :=
  .leaf slice bounds.1

end Direct300.S4514
