import Direct300.Schedule

namespace Direct300.S0778

def slice : Slice := ⟨2994840311, 2998497731, 9047782870, 9059414840, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 228589 := by decide +kernel

def plan : Schedule 2994840311 2998497731 9047782870 9059414840 :=
  .leaf slice bounds.1

end Direct300.S0778
