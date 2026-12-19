import Direct300.Schedule

namespace Direct300.S6691

def slice : Slice := ⟨23270578854, 23273899430, 77896839808, 77908483757, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207536 := by decide +kernel

def plan : Schedule 23270578854 23273899430 77896839808 77908483757 :=
  .leaf slice bounds.1

end Direct300.S6691
