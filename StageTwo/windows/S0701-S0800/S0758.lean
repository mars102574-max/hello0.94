import Direct300.Schedule

namespace Direct300.S0758

def slice : Slice := ⟨2921644545, 2925306497, 8815143477, 8826775448, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 228872 := by decide +kernel

def plan : Schedule 2921644545 2925306497 8815143477 8826775448 :=
  .leaf slice bounds.1

end Direct300.S0758
