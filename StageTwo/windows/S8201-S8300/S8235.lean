import Direct300.Schedule

namespace Direct300.S8235

def slice : Slice := ⟨28373843760, 28377134722, 95875097692, 95886741641, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205686 := by decide +kernel

def plan : Schedule 28373843760 28377134722 95875097692 95886741641 :=
  .leaf slice bounds.1

end Direct300.S8235
