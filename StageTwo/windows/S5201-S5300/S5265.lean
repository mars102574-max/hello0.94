import Direct300.Schedule

namespace Direct300.S5265

def slice : Slice := ⟨18511654639, 18515010055, 61292567957, 61304211906, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209714 := by decide +kernel

def plan : Schedule 18511654639 18515010055 61292567957 61304211906 :=
  .leaf slice bounds.1

end Direct300.S5265
