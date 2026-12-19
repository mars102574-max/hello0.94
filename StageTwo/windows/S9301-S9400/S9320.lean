import Direct300.Schedule

namespace Direct300.S9320

def slice : Slice := ⟨31934890700, 31938164253, 108508782795, 108520426744, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204598 := by decide +kernel

def plan : Schedule 31934890700 31938164253 108508782795 108520426744 :=
  .leaf slice bounds.1

end Direct300.S9320
