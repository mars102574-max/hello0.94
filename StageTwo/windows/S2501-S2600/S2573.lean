import Direct300.Schedule

namespace Direct300.S2573

def slice : Slice := ⟨9351030933, 9354495141, 29945150234, 29956795243, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216513 := by decide +kernel

def plan : Schedule 9351030933 9354495141 29945150234 29956795243 :=
  .leaf slice bounds.1

end Direct300.S2573
