import Direct300.Schedule

namespace Direct300.S8475

def slice : Slice := ⟨29163187298, 29166474203, 98669645548, 98681289497, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205432 := by decide +kernel

def plan : Schedule 29163187298 29166474203 98669645548 98681289497 :=
  .leaf slice bounds.1

end Direct300.S8475
