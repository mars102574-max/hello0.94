import Direct300.Schedule

namespace Direct300.S7681

def slice : Slice := ⟨26547944838, 26551245675, 89424349721, 89435993669, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206303 := by decide +kernel

def plan : Schedule 26547944838 26551245675 89424349721 89435993669 :=
  .leaf slice bounds.1

end Direct300.S7681
