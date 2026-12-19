import Direct300.Schedule

namespace Direct300.S9319

def slice : Slice := ⟨31931617132, 31934890700, 108497138845, 108508782795, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204598 := by decide +kernel

def plan : Schedule 31931617132 31934890700 108497138845 108508782795 :=
  .leaf slice bounds.1

end Direct300.S9319
