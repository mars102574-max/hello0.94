import Direct300.Schedule

namespace Direct300.S6692

def slice : Slice := ⟨23273899430, 23277219985, 77908483757, 77920127707, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207535 := by decide +kernel

def plan : Schedule 23273899430 23277219985 77908483757 77920127707 :=
  .leaf slice bounds.1

end Direct300.S6692
