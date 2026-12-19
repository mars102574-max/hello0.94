import Direct300.Schedule

namespace Direct300.S8106

def slice : Slice := ⟨27949164892, 27952458088, 94373028217, 94384672168, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205825 := by decide +kernel

def plan : Schedule 27949164892 27952458088 94373028217 94384672168 :=
  .leaf slice bounds.1

end Direct300.S8106
