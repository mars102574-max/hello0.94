import Direct300.Schedule

namespace Direct300.S8437

def slice : Slice := ⟨29038272552, 29041560091, 98227175472, 98238819421, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205472 := by decide +kernel

def plan : Schedule 29038272552 29041560091 98227175472 98238819421 :=
  .leaf slice bounds.1

end Direct300.S8437
