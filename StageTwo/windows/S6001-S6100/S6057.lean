import Direct300.Schedule

namespace Direct300.S6057

def slice : Slice := ⟨21160848682, 21164183643, 70514575884, 70526219836, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208436 := by decide +kernel

def plan : Schedule 21160848682 21164183643 70514575884 70526219836 :=
  .leaf slice bounds.1

end Direct300.S6057
