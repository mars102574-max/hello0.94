import Direct300.Schedule

namespace Direct300.S4429

def slice : Slice := ⟨15696155667, 15699536664, 51558226251, 51569870202, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211313 := by decide +kernel

def plan : Schedule 15696155667 15699536664 51558226251 51569870202 :=
  .leaf slice bounds.1

end Direct300.S4429
