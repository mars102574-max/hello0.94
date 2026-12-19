import Direct300.Schedule

namespace Direct300.S4518

def slice : Slice := ⟨15996933538, 16000311572, 52594537749, 52606181698, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211128 := by decide +kernel

def plan : Schedule 15996933538 16000311572 52594537749 52606181698 :=
  .leaf slice bounds.1

end Direct300.S4518
