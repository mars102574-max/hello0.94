import Direct300.Schedule

namespace Direct300.S6225

def slice : Slice := ⟨21720789257, 21724120252, 72470759386, 72482403335, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208188 := by decide +kernel

def plan : Schedule 21720789257 21724120252 72470759386 72482403335 :=
  .leaf slice bounds.1

end Direct300.S6225
