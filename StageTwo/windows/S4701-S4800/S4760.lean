import Direct300.Schedule

namespace Direct300.S4760

def slice : Slice := ⟨16813475475, 16816845763, 55412373506, 55424017457, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210643 := by decide +kernel

def plan : Schedule 16813475475 16816845763 55412373506 55424017457 :=
  .leaf slice bounds.1

end Direct300.S4760
