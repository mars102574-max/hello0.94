import Direct300.Schedule

namespace Direct300.S8438

def slice : Slice := ⟨29041560091, 29044847613, 98238819421, 98250463369, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205471 := by decide +kernel

def plan : Schedule 29041560091 29044847613 98238819421 98250463369 :=
  .leaf slice bounds.1

end Direct300.S8438
