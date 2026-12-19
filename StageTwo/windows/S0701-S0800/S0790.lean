import Direct300.Schedule

namespace Direct300.S0790

def slice : Slice := ⟨3038714686, 3042369448, 9187366506, 9198998477, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 228423 := by decide +kernel

def plan : Schedule 3038714686 3042369448 9187366506 9198998477 :=
  .leaf slice bounds.1

end Direct300.S0790
