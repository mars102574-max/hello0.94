import Direct300.Schedule

namespace Direct300.S6058

def slice : Slice := ⟨21164183643, 21167518579, 70526219836, 70537863785, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208434 := by decide +kernel

def plan : Schedule 21164183643 21167518579 70526219836 70537863785 :=
  .leaf slice bounds.1

end Direct300.S6058
