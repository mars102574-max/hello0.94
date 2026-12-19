import Direct300.Schedule

namespace Direct300.S8278

def slice : Slice := ⟨28515339645, 28518629871, 96375787514, 96387431464, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205640 := by decide +kernel

def plan : Schedule 28515339645 28518629871 96375787514 96387431464 :=
  .leaf slice bounds.1

end Direct300.S8278
