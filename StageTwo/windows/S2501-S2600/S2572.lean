import Direct300.Schedule

namespace Direct300.S2572

def slice : Slice := ⟨9347566664, 9351030933, 29933505224, 29945150234, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216517 := by decide +kernel

def plan : Schedule 9347566664 9351030933 29933505224 29945150234 :=
  .leaf slice bounds.1

end Direct300.S2572
