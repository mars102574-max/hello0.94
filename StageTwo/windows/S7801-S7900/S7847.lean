import Direct300.Schedule

namespace Direct300.S7847

def slice : Slice := ⟨27095632234, 27098930033, 91357245322, 91368889271, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206113 := by decide +kernel

def plan : Schedule 27095632234 27098930033 91357245322 91368889271 :=
  .leaf slice bounds.1

end Direct300.S7847
