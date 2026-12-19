import Direct300.Schedule

namespace Direct300.S6361

def slice : Slice := ⟨22173592746, 22176920615, 74054336504, 74065980453, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207992 := by decide +kernel

def plan : Schedule 22173592746 22176920615 74054336504 74065980453 :=
  .leaf slice bounds.1

end Direct300.S6361
