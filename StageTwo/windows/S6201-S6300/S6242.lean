import Direct300.Schedule

namespace Direct300.S6242

def slice : Slice := ⟨21777413012, 21780743612, 72668706526, 72680350475, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208163 := by decide +kernel

def plan : Schedule 21777413012 21780743612 72668706526 72680350475 :=
  .leaf slice bounds.1

end Direct300.S6242
