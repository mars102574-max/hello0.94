import Direct300.Schedule

namespace Direct300.S2654

def slice : Slice := ⟨9631437166, 9634896536, 30888395997, 30900041007, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216211 := by decide +kernel

def plan : Schedule 9631437166 9634896536 30888395997 30900041007 :=
  .leaf slice bounds.1

end Direct300.S2654
