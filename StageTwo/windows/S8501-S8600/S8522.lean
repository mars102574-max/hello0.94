import Direct300.Schedule

namespace Direct300.S8522

def slice : Slice := ⟨29317653883, 29320940008, 99216911172, 99228555121, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205383 := by decide +kernel

def plan : Schedule 29317653883 29320940008 99216911172 99228555121 :=
  .leaf slice bounds.1

end Direct300.S8522
