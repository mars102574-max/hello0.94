import Direct300.Schedule

namespace Direct300.S4983

def slice : Slice := ⟨17564292075, 17567655594, 58008974224, 58020618173, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210220 := by decide +kernel

def plan : Schedule 17564292075 17567655594 58008974224 58020618173 :=
  .leaf slice bounds.1

end Direct300.S4983
