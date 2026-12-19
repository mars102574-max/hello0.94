import Direct300.Schedule

namespace Direct300.S0617

def slice : Slice := ⟨2402834876, 2406533026, 7175035762, 7186667732, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231135 := by decide +kernel

def plan : Schedule 2402834876 2406533026 7175035762 7186667732 :=
  .leaf slice bounds.1

end Direct300.S0617
