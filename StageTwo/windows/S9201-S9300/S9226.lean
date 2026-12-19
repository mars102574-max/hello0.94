import Direct300.Schedule

namespace Direct300.S9226

def slice : Slice := ⟨31627109434, 31630384406, 107414251551, 107425895500, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204686 := by decide +kernel

def plan : Schedule 31627109434 31630384406 107414251551 107425895500 :=
  .leaf slice bounds.1

end Direct300.S9226
