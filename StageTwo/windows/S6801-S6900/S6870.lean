import Direct300.Schedule

namespace Direct300.S6870

def slice : Slice := ⟨23864622660, 23867939442, 79981106751, 79992750701, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207299 := by decide +kernel

def plan : Schedule 23864622660 23867939442 79981106751 79992750701 :=
  .leaf slice bounds.1

end Direct300.S6870
