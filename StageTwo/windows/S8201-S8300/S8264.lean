import Direct300.Schedule

namespace Direct300.S8264

def slice : Slice := ⟨28469274692, 28472565157, 96212772224, 96224416174, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205655 := by decide +kernel

def plan : Schedule 28469274692 28472565157 96212772224 96224416174 :=
  .leaf slice bounds.1

end Direct300.S8264
